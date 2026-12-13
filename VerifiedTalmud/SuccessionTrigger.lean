import VerifiedTalmud.Catalog

namespace Talmud.SuccessionTrigger
open Catalog
set_option autoImplicit false

inductive Request where | marry | money | marryFirst | moneyFirst

def evidence (p : Person) (permit : Request → Prop) :=
  p = «rav-nachman-b-yaakov» ∧ permit .marry ∧ ¬permit .money

theorem extensions (a b : Prop) :
    ∃ f, evidence «rav-nachman-b-yaakov» f ∧
      (f .marryFirst ↔ a) ∧ (f .moneyFirst ↔ b) := by
  refine ⟨fun r => match r with
    | .marry => True
    | .money => False
    | .marryFirst => a
    | .moneyFirst => b, ?_⟩
  simp [evidence]

theorem conditional_open :
    ∃ f g, evidence «rav-nachman-b-yaakov» f ∧ evidence «rav-nachman-b-yaakov» g ∧
    f .marryFirst ∧ g .marryFirst ∧ f .moneyFirst ∧ ¬g .moneyFirst := by
  obtain ⟨f,h,a,b⟩ := extensions True True
  obtain ⟨g,k,c,d⟩ := extensions True False
  exact ⟨f,g,h,k,a.mpr trivial,c.mpr trivial,b.mpr trivial,d.mp⟩

end Talmud.SuccessionTrigger
