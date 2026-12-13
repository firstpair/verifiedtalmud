import VerifiedTalmud.Catalog

namespace Talmud.GuardianLoss
open Catalog
set_option autoImplicit false

def pays (p : Person) (d o l : Nat) := o+l=d ∧ ((p=«rabbi-yochanan-b-napacha» ∧ l=0) ∨ (p=«rabbi-yose-b-chanina» ∧ o=0))

theorem shared (d o l : Nat) : pays «rabbi-yochanan-b-napacha» d o l ∧ pays «rabbi-yose-b-chanina» d o l ↔ d=0 ∧ o=0 ∧ l=0 := by
  have distinct : «rabbi-yochanan-b-napacha» ≠ «rabbi-yose-b-chanina» := by decide
  unfold pays at *
  grind

theorem swap (d o l : Nat) (h : pays «rabbi-yochanan-b-napacha» d o l) : pays «rabbi-yose-b-chanina» d l o ∧ (o=l ↔ d=0) := by
  have distinct : «rabbi-yochanan-b-napacha» ≠ «rabbi-yose-b-chanina» := by decide
  unfold pays at *
  grind

end Talmud.GuardianLoss
