import VerifiedTalmud.Catalog

namespace Talmud.ChiefServant
open Catalog
set_option autoImplicit false

def identify (p : Person) (d s : Nat) (u : Prop) := p=«doeg» ∧ (u → (∀ x y : Nat, (x=d ∨ x=s) → (y=d ∨ y=s) → x=y))

theorem unique (d s : Nat) (h : identify «doeg» d s True) : s=d := by
  unfold identify at *
  exact h.2 trivial s d (.inr rfl) (.inl rfl)

theorem gap : identify «doeg» 1 2 False ∧ identify «doeg» 1 1 False := by
  unfold identify at *
  grind

end Talmud.ChiefServant
