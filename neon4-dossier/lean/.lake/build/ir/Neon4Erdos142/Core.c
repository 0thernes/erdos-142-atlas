// Lean compiler output
// Module: Neon4Erdos142.Core
// Imports: public import Init public meta import Init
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
uint8_t lean_nat_dec_eq(lean_object*, lean_object*);
lean_object* l_List_reverse___redArg(lean_object*);
lean_object* lean_nat_mul(lean_object*, lean_object*);
lean_object* lean_nat_add(lean_object*, lean_object*);
lean_object* lean_mk_empty_array_with_capacity(lean_object*);
lean_object* lean_array_to_list(lean_object*);
lean_object* l_List_foldl___at___00Array_appendList_spec__0___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_neon4_x2derdos142_Neon4Erdos142_eraseNat(lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_neon4_x2derdos142_Neon4Erdos142_eraseNat___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_neon4_x2derdos142___private_Neon4Erdos142_Core_0__Neon4Erdos142_eraseNat_match__1_splitter___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_neon4_x2derdos142___private_Neon4Erdos142_Core_0__Neon4Erdos142_eraseNat_match__1_splitter(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_neon4_x2derdos142_List_mapTR_loop___at___00Neon4Erdos142_carryFreeList_spec__0(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_neon4_x2derdos142_List_mapTR_loop___at___00Neon4Erdos142_carryFreeList_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_neon4_x2derdos142___private_Init_Data_List_Impl_0__List_flatMapTR_go___at___00Neon4Erdos142_carryFreeList_spec__1(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_neon4_x2derdos142___private_Init_Data_List_Impl_0__List_flatMapTR_go___at___00Neon4Erdos142_carryFreeList_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_array_object lp_neon4_x2derdos142_Neon4Erdos142_carryFreeList___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* lp_neon4_x2derdos142_Neon4Erdos142_carryFreeList___closed__0 = (const lean_object*)&lp_neon4_x2derdos142_Neon4Erdos142_carryFreeList___closed__0_value;
LEAN_EXPORT lean_object* lp_neon4_x2derdos142_Neon4Erdos142_carryFreeList(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_neon4_x2derdos142_Neon4Erdos142_carryFreeList___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_neon4_x2derdos142_Neon4Erdos142_eraseNat(lean_object* v_a_1_, lean_object* v_x_2_){
_start:
{
if (lean_obj_tag(v_x_2_) == 0)
{
return v_x_2_;
}
else
{
lean_object* v_head_3_; lean_object* v_tail_4_; lean_object* v___x_6_; uint8_t v_isShared_7_; uint8_t v_isSharedCheck_13_; 
v_head_3_ = lean_ctor_get(v_x_2_, 0);
v_tail_4_ = lean_ctor_get(v_x_2_, 1);
v_isSharedCheck_13_ = !lean_is_exclusive(v_x_2_);
if (v_isSharedCheck_13_ == 0)
{
v___x_6_ = v_x_2_;
v_isShared_7_ = v_isSharedCheck_13_;
goto v_resetjp_5_;
}
else
{
lean_inc(v_tail_4_);
lean_inc(v_head_3_);
lean_dec(v_x_2_);
v___x_6_ = lean_box(0);
v_isShared_7_ = v_isSharedCheck_13_;
goto v_resetjp_5_;
}
v_resetjp_5_:
{
uint8_t v___x_8_; 
v___x_8_ = lean_nat_dec_eq(v_head_3_, v_a_1_);
if (v___x_8_ == 0)
{
lean_object* v___x_9_; lean_object* v___x_11_; 
v___x_9_ = lp_neon4_x2derdos142_Neon4Erdos142_eraseNat(v_a_1_, v_tail_4_);
if (v_isShared_7_ == 0)
{
lean_ctor_set(v___x_6_, 1, v___x_9_);
v___x_11_ = v___x_6_;
goto v_reusejp_10_;
}
else
{
lean_object* v_reuseFailAlloc_12_; 
v_reuseFailAlloc_12_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_12_, 0, v_head_3_);
lean_ctor_set(v_reuseFailAlloc_12_, 1, v___x_9_);
v___x_11_ = v_reuseFailAlloc_12_;
goto v_reusejp_10_;
}
v_reusejp_10_:
{
return v___x_11_;
}
}
else
{
lean_del_object(v___x_6_);
lean_dec(v_head_3_);
return v_tail_4_;
}
}
}
}
}
LEAN_EXPORT lean_object* lp_neon4_x2derdos142_Neon4Erdos142_eraseNat___boxed(lean_object* v_a_14_, lean_object* v_x_15_){
_start:
{
lean_object* v_res_16_; 
v_res_16_ = lp_neon4_x2derdos142_Neon4Erdos142_eraseNat(v_a_14_, v_x_15_);
lean_dec(v_a_14_);
return v_res_16_;
}
}
LEAN_EXPORT lean_object* lp_neon4_x2derdos142___private_Neon4Erdos142_Core_0__Neon4Erdos142_eraseNat_match__1_splitter___redArg(lean_object* v_x_17_, lean_object* v_h__1_18_, lean_object* v_h__2_19_){
_start:
{
if (lean_obj_tag(v_x_17_) == 0)
{
lean_object* v___x_20_; lean_object* v___x_21_; 
lean_dec(v_h__2_19_);
v___x_20_ = lean_box(0);
v___x_21_ = lean_apply_1(v_h__1_18_, v___x_20_);
return v___x_21_;
}
else
{
lean_object* v_head_22_; lean_object* v_tail_23_; lean_object* v___x_24_; 
lean_dec(v_h__1_18_);
v_head_22_ = lean_ctor_get(v_x_17_, 0);
lean_inc(v_head_22_);
v_tail_23_ = lean_ctor_get(v_x_17_, 1);
lean_inc(v_tail_23_);
lean_dec_ref_known(v_x_17_, 2);
v___x_24_ = lean_apply_2(v_h__2_19_, v_head_22_, v_tail_23_);
return v___x_24_;
}
}
}
LEAN_EXPORT lean_object* lp_neon4_x2derdos142___private_Neon4Erdos142_Core_0__Neon4Erdos142_eraseNat_match__1_splitter(lean_object* v_motive_25_, lean_object* v_x_26_, lean_object* v_h__1_27_, lean_object* v_h__2_28_){
_start:
{
if (lean_obj_tag(v_x_26_) == 0)
{
lean_object* v___x_29_; lean_object* v___x_30_; 
lean_dec(v_h__2_28_);
v___x_29_ = lean_box(0);
v___x_30_ = lean_apply_1(v_h__1_27_, v___x_29_);
return v___x_30_;
}
else
{
lean_object* v_head_31_; lean_object* v_tail_32_; lean_object* v___x_33_; 
lean_dec(v_h__1_27_);
v_head_31_ = lean_ctor_get(v_x_26_, 0);
lean_inc(v_head_31_);
v_tail_32_ = lean_ctor_get(v_x_26_, 1);
lean_inc(v_tail_32_);
lean_dec_ref_known(v_x_26_, 2);
v___x_33_ = lean_apply_2(v_h__2_28_, v_head_31_, v_tail_32_);
return v___x_33_;
}
}
}
LEAN_EXPORT lean_object* lp_neon4_x2derdos142_List_mapTR_loop___at___00Neon4Erdos142_carryFreeList_spec__0(lean_object* v_m_34_, lean_object* v_b_35_, lean_object* v_a_36_, lean_object* v_a_37_){
_start:
{
if (lean_obj_tag(v_a_36_) == 0)
{
lean_object* v___x_38_; 
v___x_38_ = l_List_reverse___redArg(v_a_37_);
return v___x_38_;
}
else
{
lean_object* v_head_39_; lean_object* v_tail_40_; lean_object* v___x_42_; uint8_t v_isShared_43_; uint8_t v_isSharedCheck_52_; 
v_head_39_ = lean_ctor_get(v_a_36_, 0);
v_tail_40_ = lean_ctor_get(v_a_36_, 1);
v_isSharedCheck_52_ = !lean_is_exclusive(v_a_36_);
if (v_isSharedCheck_52_ == 0)
{
v___x_42_ = v_a_36_;
v_isShared_43_ = v_isSharedCheck_52_;
goto v_resetjp_41_;
}
else
{
lean_inc(v_tail_40_);
lean_inc(v_head_39_);
lean_dec(v_a_36_);
v___x_42_ = lean_box(0);
v_isShared_43_ = v_isSharedCheck_52_;
goto v_resetjp_41_;
}
v_resetjp_41_:
{
lean_object* v___x_44_; lean_object* v___x_45_; lean_object* v___x_46_; lean_object* v___x_47_; lean_object* v___x_49_; 
v___x_44_ = lean_unsigned_to_nat(2u);
v___x_45_ = lean_nat_mul(v___x_44_, v_m_34_);
v___x_46_ = lean_nat_mul(v___x_45_, v_b_35_);
lean_dec(v___x_45_);
v___x_47_ = lean_nat_add(v_head_39_, v___x_46_);
lean_dec(v___x_46_);
lean_dec(v_head_39_);
if (v_isShared_43_ == 0)
{
lean_ctor_set(v___x_42_, 1, v_a_37_);
lean_ctor_set(v___x_42_, 0, v___x_47_);
v___x_49_ = v___x_42_;
goto v_reusejp_48_;
}
else
{
lean_object* v_reuseFailAlloc_51_; 
v_reuseFailAlloc_51_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_51_, 0, v___x_47_);
lean_ctor_set(v_reuseFailAlloc_51_, 1, v_a_37_);
v___x_49_ = v_reuseFailAlloc_51_;
goto v_reusejp_48_;
}
v_reusejp_48_:
{
v_a_36_ = v_tail_40_;
v_a_37_ = v___x_49_;
goto _start;
}
}
}
}
}
LEAN_EXPORT lean_object* lp_neon4_x2derdos142_List_mapTR_loop___at___00Neon4Erdos142_carryFreeList_spec__0___boxed(lean_object* v_m_53_, lean_object* v_b_54_, lean_object* v_a_55_, lean_object* v_a_56_){
_start:
{
lean_object* v_res_57_; 
v_res_57_ = lp_neon4_x2derdos142_List_mapTR_loop___at___00Neon4Erdos142_carryFreeList_spec__0(v_m_53_, v_b_54_, v_a_55_, v_a_56_);
lean_dec(v_b_54_);
lean_dec(v_m_53_);
return v_res_57_;
}
}
LEAN_EXPORT lean_object* lp_neon4_x2derdos142___private_Init_Data_List_Impl_0__List_flatMapTR_go___at___00Neon4Erdos142_carryFreeList_spec__1(lean_object* v_m_58_, lean_object* v_A_59_, lean_object* v_a_60_, lean_object* v_a_61_){
_start:
{
if (lean_obj_tag(v_a_60_) == 0)
{
lean_object* v___x_62_; 
lean_dec(v_A_59_);
v___x_62_ = lean_array_to_list(v_a_61_);
return v___x_62_;
}
else
{
lean_object* v_head_63_; lean_object* v_tail_64_; lean_object* v___x_65_; lean_object* v___x_66_; lean_object* v___x_67_; 
v_head_63_ = lean_ctor_get(v_a_60_, 0);
v_tail_64_ = lean_ctor_get(v_a_60_, 1);
v___x_65_ = lean_box(0);
lean_inc(v_A_59_);
v___x_66_ = lp_neon4_x2derdos142_List_mapTR_loop___at___00Neon4Erdos142_carryFreeList_spec__0(v_m_58_, v_head_63_, v_A_59_, v___x_65_);
v___x_67_ = l_List_foldl___at___00Array_appendList_spec__0___redArg(v_a_61_, v___x_66_);
v_a_60_ = v_tail_64_;
v_a_61_ = v___x_67_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* lp_neon4_x2derdos142___private_Init_Data_List_Impl_0__List_flatMapTR_go___at___00Neon4Erdos142_carryFreeList_spec__1___boxed(lean_object* v_m_69_, lean_object* v_A_70_, lean_object* v_a_71_, lean_object* v_a_72_){
_start:
{
lean_object* v_res_73_; 
v_res_73_ = lp_neon4_x2derdos142___private_Init_Data_List_Impl_0__List_flatMapTR_go___at___00Neon4Erdos142_carryFreeList_spec__1(v_m_69_, v_A_70_, v_a_71_, v_a_72_);
lean_dec(v_a_71_);
lean_dec(v_m_69_);
return v_res_73_;
}
}
LEAN_EXPORT lean_object* lp_neon4_x2derdos142_Neon4Erdos142_carryFreeList(lean_object* v_m_76_, lean_object* v_A_77_, lean_object* v_B_78_){
_start:
{
lean_object* v___x_79_; lean_object* v___x_80_; 
v___x_79_ = ((lean_object*)(lp_neon4_x2derdos142_Neon4Erdos142_carryFreeList___closed__0));
v___x_80_ = lp_neon4_x2derdos142___private_Init_Data_List_Impl_0__List_flatMapTR_go___at___00Neon4Erdos142_carryFreeList_spec__1(v_m_76_, v_A_77_, v_B_78_, v___x_79_);
return v___x_80_;
}
}
LEAN_EXPORT lean_object* lp_neon4_x2derdos142_Neon4Erdos142_carryFreeList___boxed(lean_object* v_m_81_, lean_object* v_A_82_, lean_object* v_B_83_){
_start:
{
lean_object* v_res_84_; 
v_res_84_ = lp_neon4_x2derdos142_Neon4Erdos142_carryFreeList(v_m_81_, v_A_82_, v_B_83_);
lean_dec(v_B_83_);
lean_dec(v_m_81_);
return v_res_84_;
}
}
lean_object* initialize_Init(uint8_t builtin);
lean_object* initialize_Init(uint8_t builtin);
void lean_initialize_runtime_module();
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_neon4_x2derdos142_Neon4Erdos142_Core(uint8_t builtin) {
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
return lean_io_result_mk_ok(lean_box(0));
}
#ifdef __cplusplus
}
#endif
