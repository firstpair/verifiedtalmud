import VerifiedTalmud.Catalog

namespace Talmud.BrineReports
open Catalog
set_option autoImplicit false

def fits (a b : Person) (t₁ t₂ e₁ e₂ : Prop) :=
  a = «rabbi-eliezer-b-hyrcanus» ∧ b = «rabbi-yose-b-chanina» ∧
  ((t₁ ∧ ¬t₂ ∧ e₂) ∨ (t₂ ∧ ¬t₁ ∧ e₁)) ∧ (t₁ → e₁) ∧ (t₂ → e₂)

theorem ambiguous :
    fits «rabbi-eliezer-b-hyrcanus» «rabbi-yose-b-chanina» True False True True ∧
    fits «rabbi-eliezer-b-hyrcanus» «rabbi-yose-b-chanina» False True True True := by
  have distinct : «rabbi-eliezer-b-hyrcanus» ≠ «rabbi-yose-b-chanina» := by decide
  unfold fits at *
  grind

theorem recover (s t e f : Prop) (h : fits «rabbi-eliezer-b-hyrcanus» «rabbi-yose-b-chanina» s t e f) :
    e ∧ f ∧ (s ↔ ¬t) := by
  have distinct : «rabbi-eliezer-b-hyrcanus» ≠ «rabbi-yose-b-chanina» := by decide
  unfold fits at *
  grind

end Talmud.BrineReports
