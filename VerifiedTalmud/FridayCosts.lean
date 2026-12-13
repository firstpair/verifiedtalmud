import VerifiedTalmud.Catalog

namespace Talmud.FridayCosts
open Catalog
set_option autoImplicit false

def expense (p : Person) (n h w : Nat) := (p=«rav» ∧ h=n ∧ w=0) ∨ (p=«rabbi-yochanan-b-napacha» ∧ h=0 ∧ w=n)

theorem same (n h w : Nat) : (expense «rav» n h w ∧ expense «rabbi-yochanan-b-napacha» n h w) ↔ n=0 ∧ h=0 ∧ w=0 := by
  have distinct : «rav» ≠ «rabbi-yochanan-b-napacha» := by decide
  unfold expense at *
  grind

theorem account (n h w : Nat) (x : expense «rav» n h w ∨ expense «rabbi-yochanan-b-napacha» n h w) : h+w=n ∧ (n>0 → (expense «rabbi-yochanan-b-napacha» n h w ↔ w>0)) := by
  have distinct : «rav» ≠ «rabbi-yochanan-b-napacha» := by decide
  unfold expense at *
  grind

end Talmud.FridayCosts
