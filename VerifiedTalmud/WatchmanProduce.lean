import VerifiedTalmud.Catalog

namespace Talmud.WatchmanProduce
open Catalog
set_option autoImplicit false

/- 0 no right, 1 local regulation, 2 Torah. Ordering here indexes the three sources. -/
def grade (p : Person) (press : Bool) (n : Nat) :=
  (p = «rav» ∧ n = press.toNat + 1) ∨ (p = «shmuel-(amora)» ∧ n = press.toNat)

theorem one_step (x : Bool) (a b : Nat)
    (ha : grade «rav» x a) (hb : grade «shmuel-(amora)» x b) : a = b+1 := by
  have h : «rav» ≠ «shmuel-(amora)» := by decide
  simp [grade,h,Ne.symm h] at ha hb
  omega

theorem both_may_eat (x : Bool) :
    (∃ a b, grade «rav» x a ∧ grade «shmuel-(amora)» x b ∧ a > 0 ∧ b > 0) ↔ x = true := by
  have h : «rav» ≠ «shmuel-(amora)» := by decide
  cases x <;> simp [grade,h,Ne.symm h]

theorem same_local_label (x y : Bool) :
    grade «rav» x 1 ∧ grade «shmuel-(amora)» y 1 ↔ x = false ∧ y = true := by
  have h : «rav» ≠ «shmuel-(amora)» := by decide
  cases x <;> cases y <;> simp [grade,h,Ne.symm h]

end Talmud.WatchmanProduce
