import VerifiedTalmud.Catalog

namespace Talmud.StrawAccess
open Catalog
set_option autoImplicit false

def straw (p : Person) (f c h : Prop) := p=«rav-ashi» ∧ (h ↔ f ∨ c)

theorem manual (f c h : Prop) (x : straw «rav-ashi» f c h) : (¬h ↔ ¬f ∧ ¬c) ∧ (¬f → (h ↔ c)) := by
  unfold straw at *
  grind

theorem change (f h : Prop) : (straw «rav-ashi» f False False ∧ straw «rav-ashi» f True h) ↔ ¬f ∧ h := by
  unfold straw at *
  grind

end Talmud.StrawAccess
