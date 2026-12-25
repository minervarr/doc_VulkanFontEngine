/-! Smoke test of the proof project: if `lake build` compiles this file the toolchain works.
Models nothing in the engine. -/
namespace VfeProofs

theorem smoke (a b : Nat) : a + b = b + a := Nat.add_comm a b

end VfeProofs

#print axioms VfeProofs.smoke
