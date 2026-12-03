import Staircase64SplitEngine

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Order64Twist2Def
open Order64Abelian LeanLRAT Staircase64SplitEngine

private def p64 (x y z : Nat) : Fin 64 := ⟨16 * (x % 4) + 4 * (y % 4) + z % 4, by omega⟩
private def gx (a : Fin 64) : Nat := a.val / 16
private def gy (a : Fin 64) : Nat := (a.val / 4) % 4
private def gz (a : Fin 64) : Nat := a.val % 4

private theorem p64_x (x y z : Nat) : gx (p64 x y z) = x % 4 := by unfold gx p64; dsimp only; omega
private theorem p64_y (x y z : Nat) : gy (p64 x y z) = y % 4 := by unfold gy p64; dsimp only; omega
private theorem p64_z (x y z : Nat) : gz (p64 x y z) = z % 4 := by unfold gz p64; dsimp only; omega

private theorem p64_eq {x1 y1 z1 x2 y2 z2 : Nat}
    (hx : x1 % 4 = x2 % 4) (hy : y1 % 4 = y2 % 4) (hz : z1 % 4 = z2 % 4) :
    p64 x1 y1 z1 = p64 x2 y2 z2 := by
  apply Fin.ext; unfold p64; dsimp only; rw [hx, hy, hz]

private theorem p64_eta (a : Fin 64) : p64 (gx a) (gy a) (gz a) = a := by
  apply Fin.ext; unfold p64 gx gy gz; have := a.isLt; dsimp only; omega

private theorem mod4_mul2_add (u v w : Fin 4) :
    (2 * ((u.val + v.val) % 4) * w.val) % 4 = (2 * u.val * w.val + 2 * v.val * w.val) % 4 := by decide +revert

private theorem mod4_mul2_add3 (u v w : Fin 4) (e : Fin 2) :
    (2 * u.val * ((v.val + w.val + 2 * e.val) % 4)) % 4 = (2 * u.val * v.val + 2 * u.val * w.val) % 4 := by decide +revert

private theorem mod4_inv_mul (x y z : Fin 4) :
    ((12 - y.val + 2 * x.val * z.val) % 4 + y.val + 2 * ((4 - x.val) % 4) * z.val) % 4 = 0 := by decide +revert

private theorem mod4_mul_inv (x y z : Fin 4) :
    (y.val + (12 - y.val + 2 * x.val * z.val) % 4 + 2 * x.val * ((12 - z.val + 2 * x.val * y.val) % 4)) % 4 = 0 := by decide +revert

private theorem gx_lt (a : Fin 64) : gx a < 4 := by unfold gx; omega
private theorem gy_lt (a : Fin 64) : gy a < 4 := by unfold gy; omega
private theorem gz_lt (a : Fin 64) : gz a < 4 := by unfold gz; omega

/-- Non-abelian class-2 order-64 exponent-4 group `Twist2` with `G' ≅ Z_2^2` (`|G'| = 4`),
    EXACT SAME order spectrum `(1, 7, 56, 0)` and EXACT SAME `448` unordered 4-APs as `Z_4^3`
    and `H_4^(2)`, yet strict pure-commutator drop `α_4(Twist2) = 34 < 36`! -/
def Twist2 : FinGroup 64 where
  mul a b := p64 (gx a + gx b) (gy a + gy b + 2 * gx a * gz b) (gz a + gz b + 2 * gx a * gy b)
  one := p64 0 0 0
  inv a := p64 (4 - gx a) (12 - gy a + 2 * gx a * gz a) (12 - gz a + 2 * gx a * gy a)
  mul_assoc a b c := by
    apply p64_eq <;> simp only [p64_x, p64_y, p64_z]
    · omega
    · have h1 := mod4_mul2_add ⟨gx a, gx_lt a⟩ ⟨gx b, gx_lt b⟩ ⟨gz c, gz_lt c⟩
      have h2 := mod4_mul2_add3 ⟨gx a, gx_lt a⟩ ⟨gz b, gz_lt b⟩ ⟨gz c, gz_lt c⟩ ⟨(gx b * gy c) % 2, Nat.mod_lt _ (by decide)⟩
      dsimp only at h1 h2
      have hpar : (gz b + gz c + 2 * gx b * gy c) % 4 = (gz b + gz c + 2 * ((gx b * gy c) % 2)) % 4 := by
        have hm : 2 * gx b * gy c = 2 * (gx b * gy c) := by ac_rfl
        omega
      rw [hpar]
      omega
    · have h1 := mod4_mul2_add ⟨gx a, gx_lt a⟩ ⟨gx b, gx_lt b⟩ ⟨gy c, gy_lt c⟩
      have h2 := mod4_mul2_add3 ⟨gx a, gx_lt a⟩ ⟨gy b, gy_lt b⟩ ⟨gy c, gy_lt c⟩ ⟨(gx b * gz c) % 2, Nat.mod_lt _ (by decide)⟩
      dsimp only at h1 h2
      have hpar : (gy b + gy c + 2 * gx b * gz c) % 4 = (gy b + gy c + 2 * ((gx b * gz c) % 2)) % 4 := by
        have hm : 2 * gx b * gz c = 2 * (gx b * gz c) := by ac_rfl
        omega
      rw [hpar]
      omega
  one_mul a := by
    refine Eq.trans ?_ (p64_eta a)
    apply p64_eq <;> simp only [p64_x, p64_y, p64_z] <;> omega
  mul_one a := by
    refine Eq.trans ?_ (p64_eta a)
    apply p64_eq <;> simp only [p64_x, p64_y, p64_z] <;> omega
  inv_mul a := by
    apply p64_eq <;> simp only [p64_x, p64_y, p64_z]
    · have := gx_lt a; omega
    · exact mod4_inv_mul ⟨gx a, gx_lt a⟩ ⟨gy a, gy_lt a⟩ ⟨gz a, gz_lt a⟩
    · exact mod4_inv_mul ⟨gx a, gx_lt a⟩ ⟨gz a, gz_lt a⟩ ⟨gy a, gy_lt a⟩
  mul_inv a := by
    apply p64_eq <;> simp only [p64_x, p64_y, p64_z]
    · have := gx_lt a; omega
    · exact mod4_mul_inv ⟨gx a, gx_lt a⟩ ⟨gy a, gy_lt a⟩ ⟨gz a, gz_lt a⟩
    · exact mod4_mul_inv ⟨gx a, gx_lt a⟩ ⟨gz a, gz_lt a⟩ ⟨gy a, gy_lt a⟩

theorem Twist2_nonabelian : ∃ a b : Fin 64, Twist2.mul a b ≠ Twist2.mul b a :=
  ⟨⟨16, by decide⟩, ⟨4, by decide⟩, by decide⟩

theorem lower_Twist2_34 : Twist2.LowerBound 34 :=
  lowerBound_of_mask Twist2 0x4bee14914eebcb4e (by decide) (by decide)

def ap4Wits : List (Nat × Nat) := [
  (0,1), (0,4), (0,5), (0,6), (0,7), (0,9), (0,16), (0,17), (0,18), (0,19), (0,20), (0,21),
  (0,22), (0,23), (0,24), (0,25), (0,26), (0,27), (0,28), (0,29), (0,30), (0,31), (0,33), (0,36),
  (0,37), (0,38), (0,39), (0,41), (1,4), (1,5), (1,6), (1,7), (1,9), (1,16), (1,17), (1,18),
  (1,19), (1,20), (1,21), (1,22), (1,23), (1,24), (1,25), (1,26), (1,27), (1,28), (1,29), (1,30),
  (1,31), (1,33), (1,36), (1,37), (1,38), (1,39), (1,41), (2,4), (2,5), (2,6), (2,7), (2,16),
  (2,17), (2,18), (2,19), (2,20), (2,21), (2,22), (2,23), (2,24), (2,25), (2,26), (2,27), (2,28),
  (2,29), (2,30), (2,31), (2,36), (2,37), (2,38), (2,39), (3,4), (3,5), (3,6), (3,7), (3,16),
  (3,17), (3,18), (3,19), (3,20), (3,21), (3,22), (3,23), (3,24), (3,25), (3,26), (3,27), (3,28),
  (3,29), (3,30), (3,31), (3,36), (3,37), (3,38), (3,39), (4,1), (4,9), (4,16), (4,17), (4,18),
  (4,19), (4,20), (4,21), (4,22), (4,23), (4,24), (4,25), (4,26), (4,27), (4,28), (4,29), (4,30),
  (4,31), (4,33), (4,36), (4,37), (4,38), (4,39), (4,41), (5,9), (5,16), (5,17), (5,18), (5,19),
  (5,20), (5,21), (5,22), (5,23), (5,24), (5,25), (5,26), (5,27), (5,28), (5,29), (5,30), (5,31),
  (5,33), (5,36), (5,37), (5,38), (5,39), (5,41), (6,16), (6,17), (6,18), (6,19), (6,20), (6,21),
  (6,22), (6,23), (6,24), (6,25), (6,26), (6,27), (6,28), (6,29), (6,30), (6,31), (6,36), (6,37),
  (6,38), (6,39), (7,16), (7,17), (7,18), (7,19), (7,20), (7,21), (7,22), (7,23), (7,24), (7,25),
  (7,26), (7,27), (7,28), (7,29), (7,30), (7,31), (7,36), (7,37), (7,38), (7,39), (8,1), (8,16),
  (8,17), (8,18), (8,19), (8,20), (8,21), (8,22), (8,23), (8,24), (8,25), (8,26), (8,27), (8,28),
  (8,29), (8,30), (8,31), (8,33), (8,41), (9,16), (9,17), (9,18), (9,19), (9,20), (9,21), (9,22),
  (9,23), (9,24), (9,25), (9,26), (9,27), (9,28), (9,29), (9,30), (9,31), (9,33), (9,41), (10,16),
  (10,17), (10,18), (10,19), (10,20), (10,21), (10,22), (10,23), (10,24), (10,25), (10,26), (10,27), (10,28),
  (10,29), (10,30), (10,31), (11,16), (11,17), (11,18), (11,19), (11,20), (11,21), (11,22), (11,23), (11,24),
  (11,25), (11,26), (11,27), (11,28), (11,29), (11,30), (11,31), (12,1), (12,16), (12,17), (12,18), (12,19),
  (12,20), (12,21), (12,22), (12,23), (12,24), (12,25), (12,26), (12,27), (12,28), (12,29), (12,30), (12,31),
  (12,33), (12,41), (13,16), (13,17), (13,18), (13,19), (13,20), (13,21), (13,22), (13,23), (13,24), (13,25),
  (13,26), (13,27), (13,28), (13,29), (13,30), (13,31), (13,33), (13,41), (14,16), (14,17), (14,18), (14,19),
  (14,20), (14,21), (14,22), (14,23), (14,24), (14,25), (14,26), (14,27), (14,28), (14,29), (14,30), (14,31),
  (15,16), (15,17), (15,18), (15,19), (15,20), (15,21), (15,22), (15,23), (15,24), (15,25), (15,26), (15,27),
  (15,28), (15,29), (15,30), (15,31), (16,1), (16,4), (16,5), (16,6), (16,7), (16,9), (16,33), (16,36),
  (16,37), (16,38), (16,39), (16,41), (17,1), (17,4), (17,5), (17,6), (17,7), (17,33), (17,36), (17,37),
  (17,38), (17,39), (17,41), (18,4), (18,5), (18,6), (18,7), (18,36), (18,37), (18,38), (18,39), (19,4),
  (19,5), (19,6), (19,7), (19,36), (19,37), (19,38), (19,39), (20,1), (20,9), (20,33), (20,36), (20,37),
  (20,38), (20,39), (20,41), (21,1), (21,33), (21,36), (21,37), (21,38), (21,39), (21,41), (22,36), (22,37),
  (22,38), (22,39), (23,36), (23,37), (23,38), (23,39), (24,9), (24,33), (24,41), (25,33), (25,41), (28,9),
  (28,33), (28,41), (29,33), (29,41), (32,1), (32,4), (32,5), (32,6), (32,7), (32,9), (33,4), (33,5),
  (33,6), (33,7), (33,9), (34,4), (34,5), (34,6), (34,7), (35,4), (35,5), (35,6), (35,7), (36,1),
  (36,9), (37,9), (40,1), (44,1), (48,1), (48,4), (48,5), (48,6), (48,7), (48,9), (49,1), (49,4),
  (49,5), (49,6), (49,7), (50,4), (50,5), (50,6), (50,7), (51,4), (51,5), (51,6), (51,7), (52,1),
  (52,9), (53,1), (56,9), (60,9)
]

end Order64Twist2Def
