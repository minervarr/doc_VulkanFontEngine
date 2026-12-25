import VfeProofs.FixedAccum
/-! # UnionWinding: nonzero-winding union on ONE slab (task T25/T26)

Mathematical MODEL on `Int` of the inner loop of the slab sweep of `core/area_union.hh`
(`areaUnionEdges`, the block `int wind = 0; for (const Ord& o : ord) { ... }`, lines 195-201 of the
file; plan `docs/05_plan_de_ejecucion.tex` T25/T26).

MODELLED (one slab, straight edges, integer x):
* a slab is the list `l : List (Int × Int)` of crossings `(x_i, d_i)`, already sorted by `x`
  (the C++ `std::sort` of `ord` by `xm`; the model needs only `x` non-decreasing), `d_i` the edge
  direction (`dir`, +1 for y0<y1 and -1 otherwise);
* `windAt l x = sum of d_i with x_i <= x` (the winding number to the right of the crossing);
* `sweepFrom 0 l` is the sweep: `wind += dir` and emit `(x, +1)` ("enters: down") when
  `before == 0 && wind != 0`, `(x, -1)` ("leaves: up") when `before != 0 && wind == 0`.

NOT MODELLED (covered only by tests: `core/tests/area_union_test.cc` (`vfe_area_union_test`),
`vfe_fidelity` overlap groups, `vfe_baker_check`, bake hashes):
* curved edges / flattening (the C++ is exact only for straight edges, as its header says);
* the partition into slabs (event heights, crossings, `1e-9` merging of `ys`, the "spans the whole
  slab" test) and the ordering of edges by `xm` of the slab midpoint (we ASSUME the list is sorted);
  ties in `x` are handled (only `x` non-decreasing is needed);
* the coarse filter and the exact detection (steps 1-2): they only decide WHETHER to run the sweep;
  a glyph without overlap is returned untouched. Nothing about their completeness is proved;
* float rounding `(float)o.xa`, the slanted shape of the emitted edges, and the connection of the
  pieces of different slabs; the model collapses each slab to its crossing abscissas.

The accumulator link (`accum_bounded`) uses the integer contribution `w * 2^16` of a full-height edge
at an integer abscissa, i.e. the fixed-point of a fully covered pixel, and `FixedAccum.union_case_safe`.
-/
namespace VfeProofs.UnionWinding

open VfeProofs.FixedAccum

/-- A crossing `(x, direction)`. -/
abbrev Cr := Int × Int

/-- Indicator of "nonzero". -/
def ind (v : Int) : Int := if v = 0 then 0 else 1

/-- Winding number at `x`: sum of the directions of crossings with `x_i <= x`. -/
def windAt (l : List Cr) (x : Int) : Int := ((l.filter (fun c => decide (c.1 ≤ x))).map (·.2)).sum

/-- Emission of one step (area_union.hh:197-198). -/
def emit (s d x : Int) : List Cr :=
  if s = 0 ∧ s + d ≠ 0 then [(x, 1)] else if s ≠ 0 ∧ s + d = 0 then [(x, -1)] else []

/-- The sweep with running winding `s` (area_union.hh:195-201). -/
def sweepFrom : Int → List Cr → List Cr
  | _, [] => []
  | s, (x, d) :: t => emit s d x ++ sweepFrom (s + d) t

/-- Sorted by abscissa (non-decreasing). -/
def Sorted (l : List Cr) : Prop := l.Pairwise (fun a b => a.1 ≤ b.1)

theorem windAt_cons (c : Cr) (t : List Cr) (x : Int) :
    windAt (c :: t) x = (if c.1 ≤ x then c.2 else 0) + windAt t x := by
  by_cases h : c.1 ≤ x <;> simp [windAt, List.filter_cons, h]

theorem windAt_append (a b : List Cr) (x : Int) : windAt (a ++ b) x = windAt a x + windAt b x := by
  unfold windAt; simp [List.filter_append]

theorem windAt_zero_of_gt {l : List Cr} {x : Int} (h : ∀ c ∈ l, x < c.1) : windAt l x = 0 := by
  induction l with
  | nil => rfl
  | cons c t ih =>
    have h1 := h c (by simp)
    rw [windAt_cons, ih (fun c hc => h c (by simp [hc]))]
    have : ¬ c.1 ≤ x := by omega
    simp [this]

theorem emit_pos {s d x : Int} (h : s = 0 ∧ s + d ≠ 0) : emit s d x = [(x, 1)] := by
  unfold emit; rw [if_pos h]

theorem emit_neg {s d x : Int} (h : s ≠ 0 ∧ s + d = 0) : emit s d x = [(x, -1)] := by
  have h1 : ¬ (s = 0 ∧ s + d ≠ 0) := by omega
  unfold emit; rw [if_neg h1, if_pos h]

theorem emit_nil {s d x : Int} (h1 : ¬ (s = 0 ∧ s + d ≠ 0)) (h2 : ¬ (s ≠ 0 ∧ s + d = 0)) :
    emit s d x = [] := by
  unfold emit; rw [if_neg h1, if_neg h2]

theorem emit_cases (s d x : Int) :
    emit s d x = [] ∨ emit s d x = [(x, 1)] ∨ emit s d x = [(x, -1)] := by
  by_cases h1 : s = 0 ∧ s + d ≠ 0
  · exact Or.inr (Or.inl (emit_pos h1))
  · by_cases h2 : s ≠ 0 ∧ s + d = 0
    · exact Or.inr (Or.inr (emit_neg h2))
    · exact Or.inl (emit_nil h1 h2)

theorem emit_fst {s d x : Int} {c : Cr} (h : c ∈ emit s d x) : c.1 = x := by
  rcases emit_cases s d x with e | e | e <;> rw [e] at h <;> simp at h
  all_goals (subst h; rfl)

theorem emit_wind (s d x y : Int) :
    windAt (emit s d x) y = if x ≤ y then ind (s + d) - ind s else 0 := by
  have key : ∀ w : Int, windAt [(x, w)] y = if x ≤ y then w else 0 := by
    intro w; by_cases hy : x ≤ y <;> simp [windAt, hy]
  by_cases h1 : s = 0 ∧ s + d ≠ 0
  · rw [emit_pos h1, key]
    have a : ind (s + d) = 1 := by unfold ind; simp [h1.2]
    have b : ind s = 0 := by unfold ind; simp [h1.1]
    rw [a, b]; by_cases hy : x ≤ y <;> simp [hy]
  · by_cases h2 : s ≠ 0 ∧ s + d = 0
    · rw [emit_neg h2, key]
      have a : ind (s + d) = 0 := by unfold ind; simp [h2.2]
      have b : ind s = 1 := by unfold ind; simp [h2.1]
      rw [a, b]; by_cases hy : x ≤ y <;> simp [hy]
    · rw [emit_nil h1 h2]
      have : ind (s + d) - ind s = 0 := by
        unfold ind
        by_cases a : s = 0 <;> by_cases b : s + d = 0 <;> simp_all
      rw [this]; by_cases hy : x ≤ y <;> simp [hy, windAt]

theorem mem_sweepFrom {s : Int} {l : List Cr} {c : Cr} (h : c ∈ sweepFrom s l) :
    ∃ d, (c.1, d) ∈ l := by
  induction l generalizing s with
  | nil => simp [sweepFrom] at h
  | cons p t ih =>
    obtain ⟨x, d⟩ := p
    simp only [sweepFrom, List.mem_append] at h
    rcases h with h | h
    · exact ⟨d, by rw [emit_fst h]; simp⟩
    · obtain ⟨e, he⟩ := ih h
      exact ⟨e, by simp [he]⟩

/-- The sweep output is sorted whenever the input is. -/
theorem sweepFrom_sorted {s : Int} {l : List Cr} (h : Sorted l) : Sorted (sweepFrom s l) := by
  unfold Sorted at *
  induction l generalizing s with
  | nil => simp [sweepFrom]
  | cons p t ih =>
    obtain ⟨x, d⟩ := p
    rw [List.pairwise_cons] at h
    simp only [sweepFrom]
    have hrest := ih (s := s + d) h.2
    rw [List.pairwise_append]
    refine ⟨?_, hrest, ?_⟩
    · rcases emit_cases s d x with e | e | e <;> rw [e] <;> simp
    · intro a ha b hb
      obtain ⟨e, he⟩ := mem_sweepFrom hb
      have := h.1 _ he
      rw [emit_fst ha]; simpa using this

/-- KEY (telescoping): the emitted contribution is exactly the change of the nonzero indicator, so
the indicator of the winding of the input equals the winding of the output. -/
theorem sweep_telescope {l : List Cr} (hs : Sorted l) (s x : Int) :
    ind s + windAt (sweepFrom s l) x = ind (s + windAt l x) := by
  unfold Sorted at hs
  induction l generalizing s with
  | nil => simp [sweepFrom, windAt]
  | cons p t ih =>
    obtain ⟨x0, d⟩ := p
    rw [List.pairwise_cons] at hs
    simp only [sweepFrom, windAt_append, windAt_cons, emit_wind]
    have := ih hs.2 (s + d)
    by_cases hx : x0 ≤ x
    · simp only [hx, if_true]
      have e : s + (d + windAt t x) = (s + d) + windAt t x := by omega
      simp only [if_pos hx] at *
      rw [e]; omega
    · have hz : windAt t x = 0 := windAt_zero_of_gt (fun c hc => by have := hs.1 c hc; simp at this; omega)
      have hz2 : windAt (sweepFrom (s + d) t) x = 0 := by
        apply windAt_zero_of_gt
        intro c hc
        obtain ⟨e, he⟩ := mem_sweepFrom hc
        have := hs.1 _ he
        simp at this; omega
      simp [hx, hz2, hz]

/-- (a) Models: inside a slab, the winding of the sweep output at every `x` is the indicator of
"nonzero winding" of the input (the union). `area_union.hh` slab loop. Tests: `area_union_test.cc`,
`vfe_fidelity`. -/
theorem union_indicator {l : List Cr} (hs : Sorted l) (x : Int) :
    windAt (sweepFrom 0 l) x = ind (windAt l x) := by
  have := sweep_telescope hs 0 x
  simpa [ind] using this

/-- (b) Models: after the replacement the winding of every point is 0 or 1, for ANY orientation of
the input (the consistency assumption of the code is only needed to be close to the real shape, not
for this property). Tests: `area_union_test.cc` (coverage vs exact areas), `vfe_baker_check`. -/
theorem union_winding_01 {l : List Cr} (hs : Sorted l) (x : Int) :
    windAt (sweepFrom 0 l) x = 0 ∨ windAt (sweepFrom 0 l) x = 1 := by
  rw [union_indicator hs]; unfold ind; split <;> simp

/-- Alternating `+1, -1, ...` shape: running sum from `c` stays in {0,1}, each step is ±1. -/
def OkPrefix : Int → List Cr → Prop
  | _, [] => True
  | c, (_, w) :: t => (w = 1 ∨ w = -1) ∧ (c + w = 0 ∨ c + w = 1) ∧ OkPrefix (c + w) t

theorem ind_zero {s : Int} (h : s = 0) : ind s = 0 := by unfold ind; simp [h]
theorem ind_ne {s : Int} (h : s ≠ 0) : ind s = 1 := by unfold ind; simp [h]

theorem sweep_ok (l : List Cr) : ∀ s : Int, OkPrefix (ind s) (sweepFrom s l) := by
  induction l with
  | nil => intro s; simp [sweepFrom, OkPrefix]
  | cons p t ih =>
    intro s
    obtain ⟨x, d⟩ := p
    have h := ih (s + d)
    simp only [sweepFrom]
    by_cases h1 : s = 0 ∧ s + d ≠ 0
    · rw [emit_pos h1, ind_zero h1.1]
      rw [ind_ne h1.2] at h
      exact ⟨Or.inl rfl, by omega, by simpa using h⟩
    · by_cases h2 : s ≠ 0 ∧ s + d = 0
      · rw [emit_neg h2, ind_ne h2.1]
        rw [ind_zero h2.2] at h
        exact ⟨Or.inr rfl, by omega, by simpa using h⟩
      · rw [emit_nil h1 h2, List.nil_append]
        have : ind s = ind (s + d) := by
          unfold ind
          by_cases a : s = 0 <;> by_cases b : s + d = 0 <;> simp_all
        rw [this]; exact h

/-- Idempotence core: an `OkPrefix` list starting in {0,1} is a fixed point of the sweep. -/
theorem sweep_fix {l : List Cr} : ∀ {c : Int}, (c = 0 ∨ c = 1) → OkPrefix c l → sweepFrom c l = l := by
  induction l with
  | nil => intros; rfl
  | cons p t ih =>
    intro c hc h
    obtain ⟨x, w⟩ := p
    obtain ⟨hw, hcw, ht⟩ := h
    have := ih hcw ht
    simp only [sweepFrom, this]
    rcases hw with rfl | rfl <;> rcases hc with rfl | rfl
    · rw [emit_pos (by omega)]; rfl
    · omega
    · omega
    · rw [emit_neg (by omega)]; rfl

/-- (c) Models: applying the union step to its own output changes nothing (the second pass sees only
`+1,-1` alternating crossings). Test: `area_union_test.cc` (re-union), bake hashes. -/
theorem union_idempotent (l : List Cr) : sweepFrom 0 (sweepFrom 0 l) = sweepFrom 0 l := by
  have := sweep_ok l 0
  simp only [ind] at this
  exact sweep_fix (Or.inl rfl) this

/-! ## Intervals `[x_a, x_b)` -/

/-- Pairs consecutive crossings into the intervals `[x_a, x_b)` (enter, leave). -/
def ivs : List Cr → List (Int × Int)
  | (a, _) :: (b, _) :: t => (a, b) :: ivs t
  | _ => []

attribute [local instance] Classical.propDecidable

def Covered (l : List (Int × Int)) (x : Int) : Prop := ∃ iv ∈ l, iv.1 ≤ x ∧ x < iv.2

theorem covered_cons (a b : Int) (r : List (Int × Int)) (x : Int) :
    Covered ((a, b) :: r) x ↔ (a ≤ x ∧ x < b) ∨ Covered r x := by
  unfold Covered; simp

theorem ivs_ge {m : Int} : ∀ {l : List Cr}, (∀ c ∈ l, m ≤ c.1) → ∀ iv ∈ ivs l, m ≤ iv.1 := by
  intro l
  induction l using ivs.induct with
  | case1 a w b w' t ih =>
    intro h iv hiv
    simp only [ivs, List.mem_cons] at hiv
    rcases hiv with rfl | hiv
    · exact h (a, w) (by simp)
    · exact ih (fun c hc => h c (by simp [hc])) iv hiv
  | case2 l hl => intro _ iv hiv; simp [ivs, hl] at hiv

theorem windAt_intervals : ∀ {l : List Cr}, Sorted l → OkPrefix 0 l → (l.map (·.2)).sum = 0 →
    ∀ x, windAt l x = if Covered (ivs l) x then 1 else 0 := by
  intro l
  induction l using ivs.induct with
  | case1 a w b w' t ih =>
    intro hs hok hsum x
    unfold Sorted at hs
    simp only [List.pairwise_cons] at hs
    obtain ⟨hA, hbt0, ht⟩ := hs
    have hat : ∀ c ∈ t, a ≤ c.1 := fun c hc => by simpa using hA c (by simp [hc])
    have hbt : ∀ c ∈ t, b ≤ c.1 := fun c hc => by simpa using hbt0 c hc
    obtain ⟨hw, hw1, hw3, hw4, hrest⟩ := hok
    have hw1' : w = 1 := by omega
    have hw' : w' = -1 := by omega
    have hab : a ≤ b := by simpa using hA (b, w') (by simp)
    subst hw1' hw'
    have hsum' : (t.map (·.2)).sum = 0 := by simp at hsum; omega
    have hrest' : OkPrefix 0 t := by simpa using hrest
    have ih' := ih ht hrest' hsum'
    rw [windAt_cons, windAt_cons]
    have hnc : x < a → ¬ Covered (ivs t) x := by
      rintro hx ⟨iv, hiv, h1, _⟩
      have := ivs_ge (m := a) (fun c hc => hat c hc) iv hiv
      omega
    simp only [ivs, covered_cons]
    by_cases hP : Covered (ivs t) x
    · have : a ≤ x := by
        by_cases h : a ≤ x
        · exact h
        · exact absurd hP (hnc (by omega))
      by_cases hxb : b ≤ x
      · simp [ih' x, hP, this, hxb]
      · have hz : windAt t x = 0 := windAt_zero_of_gt (fun c hc => by have := hbt c hc; omega)
        have := ih' x
        rw [hz] at this
        simp [hP] at this
    · by_cases hxa : a ≤ x
      · by_cases hxb : b ≤ x
        · have h2 := ih' x
          simp [hP] at h2
          have : ¬ (a ≤ x ∧ x < b) := by omega
          simp [hxa, hxb, h2, this, hP]
        · have hz : windAt t x = 0 := windAt_zero_of_gt (fun c hc => by have := hbt c hc; omega)
          have : (a ≤ x ∧ x < b) := by omega
          simp [hxa, hxb, hz, this]
      · have hz : windAt t x = 0 := windAt_zero_of_gt (fun c hc => by have := hat c hc; omega)
        have hxb : ¬ b ≤ x := by omega
        have : ¬ (a ≤ x ∧ x < b) := by omega
        simp [hxa, hxb, hz, this, hP]
  | case2 l hl =>
    intro hs hok hsum x
    match l, hl with
    | [], _ => simp [windAt, ivs, Covered]
    | [(a, w)], _ =>
      simp only [OkPrefix] at hok
      simp at hsum; omega
    | (_ :: _ :: _), h => exact absurd rfl (h _ _ _ _ _)

theorem emit_sum (s d x : Int) : ((emit s d x).map (·.2)).sum = ind (s + d) - ind s := by
  by_cases h1 : s = 0 ∧ s + d ≠ 0
  · rw [emit_pos h1, ind_ne h1.2, ind_zero h1.1]; simp
  · by_cases h2 : s ≠ 0 ∧ s + d = 0
    · rw [emit_neg h2, ind_zero h2.2, ind_ne h2.1]; simp
    · rw [emit_nil h1 h2]
      unfold ind
      by_cases a : s = 0 <;> by_cases b : s + d = 0 <;> simp_all

theorem sweep_sum (l : List Cr) : ∀ s : Int,
    ind s + ((sweepFrom s l).map (·.2)).sum = ind (s + (l.map (·.2)).sum) := by
  induction l with
  | nil => intro s; simp [sweepFrom]
  | cons p t ih =>
    intro s
    obtain ⟨x, d⟩ := p
    have := ih (s + d)
    have e := emit_sum s d x
    simp only [sweepFrom, List.map_append, List.sum_append, List.map_cons, List.sum_cons]
    have e2 : s + (d + (t.map (·.2)).sum) = s + d + (t.map (·.2)).sum := by omega
    rw [e2]; omega

/-- (a, interval form) Models: for a slab whose crossings sum to 0 (closed contours), the union is
exactly the union of the intervals `[x_a, x_b)` between consecutive emitted crossings:
`windAt out x = 1` iff `x` lies in some interval. -/
theorem union_is_intervals {l : List Cr} (hs : Sorted l) (hz : (l.map (·.2)).sum = 0) (x : Int) :
    windAt (sweepFrom 0 l) x = if Covered (ivs (sweepFrom 0 l)) x then 1 else 0 := by
  have hok := sweep_ok l 0
  simp only [ind] at hok
  refine windAt_intervals (sweepFrom_sorted hs) hok ?_ x
  have := sweep_sum l 0
  rw [hz] at this
  simp [ind] at this
  omega

/-! ## Link with the fixed-point accumulator (`FixedAccum`, bound `B = 8421375`) -/

/-- ILLUSTRATIVE arithmetic link, NOT a proof of the real accumulator bound. It takes the value
`2^16 * windAt out c` (written by hand here, not derived from `FixedAccum.runSum` or from
`areaAccumulateEdge`), which is what a FULL-HEIGHT VERTICAL edge at an integer `x` would add to a
cell: each crossing adds `w * 2^16`. After the union step `windAt out c` is `0` or `1`, hence
`|s| <= 2^16 <= B` and `FixedAccum.union_case_safe` applies (no int32 overflow in
`area_raster.hh:210-212`, coverage `<= 255`). NOT covered: slanted edges, sums over several slabs
in one pixel, per-term float rounding (`area_raster.hh:159`), the claim that the union area per
pixel is `<= 1`. Tests: `area_union_test.cc`, `vfe_baker_check`. -/
theorem accum_bounded {l : List Cr} (hs : Sorted l) (c : Int) :
    ((2 ^ kAreaShift : Int) * windAt (sweepFrom 0 l) c).natAbs ≤ 2 ^ kAreaShift ∧
    ((2 ^ kAreaShift : Int) * windAt (sweepFrom 0 l) c).natAbs ≤ B ∧
    ((((2 ^ kAreaShift : Int) * windAt (sweepFrom 0 l) c).natAbs : Int) * 255 + 2 ^ (kAreaShift - 1)
        ≤ i32max ∧
      cov 255 kAreaShift (((2 ^ kAreaShift : Int) * windAt (sweepFrom 0 l) c).natAbs) ≤ 255) := by
  have h01 := union_winding_01 hs c
  have hle : ((2 ^ kAreaShift : Int) * windAt (sweepFrom 0 l) c).natAbs ≤ 2 ^ kAreaShift := by
    rcases h01 with h | h <;> rw [h] <;> simp
  exact ⟨hle, Nat.le_trans hle (by unfold B kAreaShift; decide), union_case_safe _ hle⟩

#print axioms union_indicator
#print axioms union_winding_01
#print axioms union_idempotent
#print axioms union_is_intervals
#print axioms accum_bounded

end VfeProofs.UnionWinding
