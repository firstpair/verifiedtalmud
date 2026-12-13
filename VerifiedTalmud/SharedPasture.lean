import VerifiedTalmud.Catalog

namespace Talmud.SharedPasture
open Catalog
set_option autoImplicit false

def division (p : Person) (v a b : Nat) := a+b=v ∧ (p=«rabbi-tarfon» ∧ a=b ∨ p=«rabbi-akiva» ∧ b=0)

theorem difference (v a b c d : Nat) (x : division «rabbi-tarfon» v a b) (y : division «rabbi-akiva» v c d) : c-a=b ∧ d=0 ∧ c=2*a := by
  have distinct : «rabbi-tarfon» ≠ «rabbi-akiva» := by decide
  unfold division at *
  grind

theorem common (v a b : Nat) : (division «rabbi-tarfon» v a b ∧ division «rabbi-akiva» v a b) ↔ v=0 ∧ a=0 ∧ b=0 := by
  have distinct : «rabbi-tarfon» ≠ «rabbi-akiva» := by decide
  unfold division at *
  grind

end Talmud.SharedPasture
