#version 450
layout(constant_id = 1) const int LINEAR_SURFACE = 0;
layout(set = 0, binding = 0) uniform sampler2DArray atlas;
layout(location = 0) in vec2 vUv;
layout(location = 1) in vec4 vColor;
layout(location = 2) flat in uint vLayer;
layout(location = 0) out vec4 outColor;
vec3 srgbToLinear(vec3 c) {
  return mix(pow((c + 0.055) / 1.055, vec3(2.4)), c / 12.92, lessThanEqual(c, vec3(0.04045)));
}
vec3 linearToSrgb(vec3 c) {
  return mix(1.055 * pow(c, vec3(1.0 / 2.4)) - 0.055, c * 12.92, lessThanEqual(c, vec3(0.0031308)));
}
void main() {
  float cov = vColor.a * texture(atlas, vec3(vUv, float(vLayer))).r;
  vec3 lin = srgbToLinear(vColor.rgb) * cov;
  if (LINEAR_SURFACE != 0) outColor = vec4(lin, cov);
  else outColor = vec4(linearToSrgb(lin), cov);
}
