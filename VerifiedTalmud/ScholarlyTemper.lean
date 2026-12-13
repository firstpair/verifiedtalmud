import VerifiedTalmud.Catalog

namespace Talmud.ScholarlyTemper
open Catalog
set_option autoImplicit false

def readings (p : Person) (s f t c : Prop) := p=«rava» ∧ (s ∧ t → c) ∨ p=«rav-ashi» ∧ (s → f)

theorem joint (f t c : Prop) (x : readings «rava» True f t c) (y : readings «rav-ashi» True f t c) : f ∧ (¬c → ¬t) := by
  have distinct : «rava» ≠ «rav-ashi» := by decide
  unfold readings at *
  grind

theorem counter (c : Prop) : readings «rava» True True False c ∧ readings «rav-ashi» True True False c := by
  have distinct : «rava» ≠ «rav-ashi» := by decide
  unfold readings at *
  grind

end Talmud.ScholarlyTemper
