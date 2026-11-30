// Lean compiler output
// Module: Neon4Erdos142
// Imports: public import Init public meta import Init public import Neon4Erdos142.Core public import Neon4Erdos142.Saturation public import Neon4Erdos142.Base4Saturation public import Neon4Erdos142.Base5Saturation4 public import Neon4Erdos142.SoSBarrier public import Neon4Erdos142.PatchedGrammarRefutation public import Neon4Erdos142.FormalAudit public import Neon4Erdos142.Reductions public import Neon4Erdos142.ExactWitnesses public import Neon4Erdos142.TranscriptUnstudiedAudits
#include <lean/lean.h>
#if defined(__clang__)
#pragma clang diagnostic ignored "-Wunused-parameter"
#pragma clang diagnostic ignored "-Wunused-label"
#elif defined(__GNUC__) && !defined(__CLANG__)
#pragma GCC diagnostic ignored "-Wunused-parameter"
#pragma GCC diagnostic ignored "-Wunused-label"
#pragma GCC diagnostic ignored "-Wunused-but-set-variable"
#endif
#ifdef __cplusplus
extern "C" {
#endif
lean_object* initialize_Init(uint8_t builtin);
lean_object* initialize_Init(uint8_t builtin);
lean_object* initialize_neon4_x2derdos142_Neon4Erdos142_Core(uint8_t builtin);
lean_object* initialize_neon4_x2derdos142_Neon4Erdos142_Saturation(uint8_t builtin);
lean_object* initialize_neon4_x2derdos142_Neon4Erdos142_Base4Saturation(uint8_t builtin);
lean_object* initialize_neon4_x2derdos142_Neon4Erdos142_Base5Saturation4(uint8_t builtin);
lean_object* initialize_neon4_x2derdos142_Neon4Erdos142_SoSBarrier(uint8_t builtin);
lean_object* initialize_neon4_x2derdos142_Neon4Erdos142_PatchedGrammarRefutation(uint8_t builtin);
lean_object* initialize_neon4_x2derdos142_Neon4Erdos142_FormalAudit(uint8_t builtin);
lean_object* initialize_neon4_x2derdos142_Neon4Erdos142_Reductions(uint8_t builtin);
lean_object* initialize_neon4_x2derdos142_Neon4Erdos142_ExactWitnesses(uint8_t builtin);
lean_object* initialize_neon4_x2derdos142_Neon4Erdos142_TranscriptUnstudiedAudits(uint8_t builtin);
void lean_initialize_runtime_module();
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_neon4_x2derdos142_Neon4Erdos142(uint8_t builtin) {
lean_object * res;
if (_G_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_initialized = true;
lean_initialize_runtime_module();
res = initialize_Init(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_neon4_x2derdos142_Neon4Erdos142_Core(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_neon4_x2derdos142_Neon4Erdos142_Saturation(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_neon4_x2derdos142_Neon4Erdos142_Base4Saturation(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_neon4_x2derdos142_Neon4Erdos142_Base5Saturation4(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_neon4_x2derdos142_Neon4Erdos142_SoSBarrier(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_neon4_x2derdos142_Neon4Erdos142_PatchedGrammarRefutation(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_neon4_x2derdos142_Neon4Erdos142_FormalAudit(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_neon4_x2derdos142_Neon4Erdos142_Reductions(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_neon4_x2derdos142_Neon4Erdos142_ExactWitnesses(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_neon4_x2derdos142_Neon4Erdos142_TranscriptUnstudiedAudits(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return lean_io_result_mk_ok(lean_box(0));
}
#ifdef __cplusplus
}
#endif
