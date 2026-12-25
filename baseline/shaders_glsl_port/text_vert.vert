#version 450
layout(push_constant) uniform Push { vec2 screen; vec2 scroll; } push;
layout(location = 0) in vec2 inPos;
layout(location = 1) in vec2 inUv;
layout(location = 2) in vec4 inColor;
layout(location = 3) in float inPage;
layout(location = 0) out vec2 vUv;
layout(location = 1) out vec4 vColor;
layout(location = 2) flat out uint vLayer;
void main() {
  vec2 pos = inPos + push.scroll;
  vec2 ndc = pos / push.screen * 2.0 - 1.0;
  gl_Position = vec4(ndc, 0.0, 1.0);
  vUv = inUv;
  vColor = inColor;
  vLayer = uint(inPage + 0.5);
}
