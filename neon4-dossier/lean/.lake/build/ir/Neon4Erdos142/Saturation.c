// Lean compiler output
// Module: Neon4Erdos142.Saturation
// Imports: public import Init public meta import Init public import Neon4Erdos142.Core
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
lean_object* lean_nat_mul(lean_object*, lean_object*);
lean_object* lean_nat_sub(lean_object*, lean_object*);
lean_object* lean_nat_add(lean_object*, lean_object*);
lean_object* lean_nat_shiftr(lean_object*, lean_object*);
lean_object* lean_array_to_list(lean_object*);
uint8_t lean_nat_dec_le(lean_object*, lean_object*);
lean_object* l_List_foldl___at___00Array_appendList_spec__0___redArg(lean_object*, lean_object*);
lean_object* lean_mk_empty_array_with_capacity(lean_object*);
lean_object* l_List_appendTR___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_neon4_x2derdos142_Neon4Erdos142_pairBlockers(lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_neon4_x2derdos142_Neon4Erdos142_pairBlockers___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_neon4_x2derdos142_Neon4Erdos142_pairBlockersSym(lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_neon4_x2derdos142_Neon4Erdos142_pairBlockersSym___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_neon4_x2derdos142___private_Init_Data_List_Impl_0__List_flatMapTR_go___at___00Neon4Erdos142_allBlockers_spec__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_neon4_x2derdos142___private_Init_Data_List_Impl_0__List_flatMapTR_go___at___00Neon4Erdos142_allBlockers_spec__0___boxed(lean_object*, lean_object*, lean_object*);
static const lean_array_object lp_neon4_x2derdos142_Neon4Erdos142_allBlockers___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* lp_neon4_x2derdos142_Neon4Erdos142_allBlockers___closed__0 = (const lean_object*)&lp_neon4_x2derdos142_Neon4Erdos142_allBlockers___closed__0_value;
LEAN_EXPORT lean_object* lp_neon4_x2derdos142_Neon4Erdos142_allBlockers(lean_object*);
LEAN_EXPORT lean_object* lp_neon4_x2derdos142_Neon4Erdos142_allBlockers___boxed(lean_object*);
LEAN_EXPORT lean_object* lp_neon4_x2derdos142___private_Neon4Erdos142_Saturation_0__Neon4Erdos142_allBlockers_match__1_splitter___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_neon4_x2derdos142___private_Neon4Erdos142_Saturation_0__Neon4Erdos142_allBlockers_match__1_splitter(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_neon4_x2derdos142_Neon4Erdos142_pairBlockers(lean_object* v_a_1_, lean_object* v_b_2_){
_start:
{
lean_object* v___x_3_; lean_object* v___x_4_; lean_object* v___x_5_; lean_object* v___x_6_; lean_object* v___x_7_; lean_object* v___x_8_; lean_object* v___x_9_; lean_object* v___x_10_; lean_object* v___x_11_; lean_object* v___x_12_; lean_object* v___x_13_; lean_object* v___x_14_; 
v___x_3_ = lean_unsigned_to_nat(2u);
v___x_4_ = lean_nat_mul(v___x_3_, v_a_1_);
v___x_5_ = lean_nat_sub(v___x_4_, v_b_2_);
lean_dec(v___x_4_);
v___x_6_ = lean_nat_add(v_a_1_, v_b_2_);
v___x_7_ = lean_unsigned_to_nat(1u);
v___x_8_ = lean_nat_shiftr(v___x_6_, v___x_7_);
lean_dec(v___x_6_);
v___x_9_ = lean_nat_mul(v___x_3_, v_b_2_);
v___x_10_ = lean_nat_sub(v___x_9_, v_a_1_);
lean_dec(v___x_9_);
v___x_11_ = lean_box(0);
v___x_12_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_12_, 0, v___x_10_);
lean_ctor_set(v___x_12_, 1, v___x_11_);
v___x_13_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_13_, 0, v___x_8_);
lean_ctor_set(v___x_13_, 1, v___x_12_);
v___x_14_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_14_, 0, v___x_5_);
lean_ctor_set(v___x_14_, 1, v___x_13_);
return v___x_14_;
}
}
LEAN_EXPORT lean_object* lp_neon4_x2derdos142_Neon4Erdos142_pairBlockers___boxed(lean_object* v_a_15_, lean_object* v_b_16_){
_start:
{
lean_object* v_res_17_; 
v_res_17_ = lp_neon4_x2derdos142_Neon4Erdos142_pairBlockers(v_a_15_, v_b_16_);
lean_dec(v_b_16_);
lean_dec(v_a_15_);
return v_res_17_;
}
}
LEAN_EXPORT lean_object* lp_neon4_x2derdos142_Neon4Erdos142_pairBlockersSym(lean_object* v_a_18_, lean_object* v_b_19_){
_start:
{
uint8_t v___x_20_; 
v___x_20_ = lean_nat_dec_le(v_a_18_, v_b_19_);
if (v___x_20_ == 0)
{
lean_object* v___x_21_; 
v___x_21_ = lp_neon4_x2derdos142_Neon4Erdos142_pairBlockers(v_b_19_, v_a_18_);
return v___x_21_;
}
else
{
lean_object* v___x_22_; 
v___x_22_ = lp_neon4_x2derdos142_Neon4Erdos142_pairBlockers(v_a_18_, v_b_19_);
return v___x_22_;
}
}
}
LEAN_EXPORT lean_object* lp_neon4_x2derdos142_Neon4Erdos142_pairBlockersSym___boxed(lean_object* v_a_23_, lean_object* v_b_24_){
_start:
{
lean_object* v_res_25_; 
v_res_25_ = lp_neon4_x2derdos142_Neon4Erdos142_pairBlockersSym(v_a_23_, v_b_24_);
lean_dec(v_b_24_);
lean_dec(v_a_23_);
return v_res_25_;
}
}
LEAN_EXPORT lean_object* lp_neon4_x2derdos142___private_Init_Data_List_Impl_0__List_flatMapTR_go___at___00Neon4Erdos142_allBlockers_spec__0(lean_object* v_head_26_, lean_object* v_a_27_, lean_object* v_a_28_){
_start:
{
if (lean_obj_tag(v_a_27_) == 0)
{
lean_object* v___x_29_; 
v___x_29_ = lean_array_to_list(v_a_28_);
return v___x_29_;
}
else
{
lean_object* v_head_30_; lean_object* v_tail_31_; lean_object* v___x_32_; lean_object* v___x_33_; 
v_head_30_ = lean_ctor_get(v_a_27_, 0);
v_tail_31_ = lean_ctor_get(v_a_27_, 1);
v___x_32_ = lp_neon4_x2derdos142_Neon4Erdos142_pairBlockersSym(v_head_26_, v_head_30_);
v___x_33_ = l_List_foldl___at___00Array_appendList_spec__0___redArg(v_a_28_, v___x_32_);
v_a_27_ = v_tail_31_;
v_a_28_ = v___x_33_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* lp_neon4_x2derdos142___private_Init_Data_List_Impl_0__List_flatMapTR_go___at___00Neon4Erdos142_allBlockers_spec__0___boxed(lean_object* v_head_35_, lean_object* v_a_36_, lean_object* v_a_37_){
_start:
{
lean_object* v_res_38_; 
v_res_38_ = lp_neon4_x2derdos142___private_Init_Data_List_Impl_0__List_flatMapTR_go___at___00Neon4Erdos142_allBlockers_spec__0(v_head_35_, v_a_36_, v_a_37_);
lean_dec(v_a_36_);
lean_dec(v_head_35_);
return v_res_38_;
}
}
LEAN_EXPORT lean_object* lp_neon4_x2derdos142_Neon4Erdos142_allBlockers(lean_object* v_x_41_){
_start:
{
if (lean_obj_tag(v_x_41_) == 0)
{
return v_x_41_;
}
else
{
lean_object* v_head_42_; lean_object* v_tail_43_; lean_object* v___x_44_; lean_object* v___x_45_; lean_object* v___x_46_; lean_object* v___x_47_; 
v_head_42_ = lean_ctor_get(v_x_41_, 0);
v_tail_43_ = lean_ctor_get(v_x_41_, 1);
v___x_44_ = ((lean_object*)(lp_neon4_x2derdos142_Neon4Erdos142_allBlockers___closed__0));
v___x_45_ = lp_neon4_x2derdos142___private_Init_Data_List_Impl_0__List_flatMapTR_go___at___00Neon4Erdos142_allBlockers_spec__0(v_head_42_, v_tail_43_, v___x_44_);
v___x_46_ = lp_neon4_x2derdos142_Neon4Erdos142_allBlockers(v_tail_43_);
v___x_47_ = l_List_appendTR___redArg(v___x_45_, v___x_46_);
return v___x_47_;
}
}
}
LEAN_EXPORT lean_object* lp_neon4_x2derdos142_Neon4Erdos142_allBlockers___boxed(lean_object* v_x_48_){
_start:
{
lean_object* v_res_49_; 
v_res_49_ = lp_neon4_x2derdos142_Neon4Erdos142_allBlockers(v_x_48_);
lean_dec(v_x_48_);
return v_res_49_;
}
}
LEAN_EXPORT lean_object* lp_neon4_x2derdos142___private_Neon4Erdos142_Saturation_0__Neon4Erdos142_allBlockers_match__1_splitter___redArg(lean_object* v_x_50_, lean_object* v_h__1_51_, lean_object* v_h__2_52_){
_start:
{
if (lean_obj_tag(v_x_50_) == 0)
{
lean_object* v___x_53_; lean_object* v___x_54_; 
lean_dec(v_h__2_52_);
v___x_53_ = lean_box(0);
v___x_54_ = lean_apply_1(v_h__1_51_, v___x_53_);
return v___x_54_;
}
else
{
lean_object* v_head_55_; lean_object* v_tail_56_; lean_object* v___x_57_; 
lean_dec(v_h__1_51_);
v_head_55_ = lean_ctor_get(v_x_50_, 0);
lean_inc(v_head_55_);
v_tail_56_ = lean_ctor_get(v_x_50_, 1);
lean_inc(v_tail_56_);
lean_dec_ref_known(v_x_50_, 2);
v___x_57_ = lean_apply_2(v_h__2_52_, v_head_55_, v_tail_56_);
return v___x_57_;
}
}
}
LEAN_EXPORT lean_object* lp_neon4_x2derdos142___private_Neon4Erdos142_Saturation_0__Neon4Erdos142_allBlockers_match__1_splitter(lean_object* v_motive_58_, lean_object* v_x_59_, lean_object* v_h__1_60_, lean_object* v_h__2_61_){
_start:
{
if (lean_obj_tag(v_x_59_) == 0)
{
lean_object* v___x_62_; lean_object* v___x_63_; 
lean_dec(v_h__2_61_);
v___x_62_ = lean_box(0);
v___x_63_ = lean_apply_1(v_h__1_60_, v___x_62_);
return v___x_63_;
}
else
{
lean_object* v_head_64_; lean_object* v_tail_65_; lean_object* v___x_66_; 
lean_dec(v_h__1_60_);
v_head_64_ = lean_ctor_get(v_x_59_, 0);
lean_inc(v_head_64_);
v_tail_65_ = lean_ctor_get(v_x_59_, 1);
lean_inc(v_tail_65_);
lean_dec_ref_known(v_x_59_, 2);
v___x_66_ = lean_apply_2(v_h__2_61_, v_head_64_, v_tail_65_);
return v___x_66_;
}
}
}
lean_object* initialize_Init(uint8_t builtin);
lean_object* initialize_Init(uint8_t builtin);
lean_object* initialize_neon4_x2derdos142_Neon4Erdos142_Core(uint8_t builtin);
void lean_initialize_runtime_module();
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_neon4_x2derdos142_Neon4Erdos142_Saturation(uint8_t builtin) {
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
return lean_io_result_mk_ok(lean_box(0));
}
#ifdef __cplusplus
}
#endif
