import VerifiedTalmud.Catalog

namespace Talmud.BuyerSilence
open Catalog
set_option autoImplicit false

inductive Security where | guarantor | sacred | buyer

def question (asker : Person) (rule : Security → Prop) :=
  asker = «rav-yosef-b-rava» ∧ rule .guarantor ∧ rule .sacred

theorem undecided (answer : Prop) :
    ∃ f, question «rav-yosef-b-rava» f ∧ (f .buyer ↔ answer) := by
  exact ⟨fun x => x ≠ .buyer ∨ answer,by simp [question]⟩

theorem decisive (f g : Security → Prop) (a : question «rav-yosef-b-rava» f)
    (b : question «rav-yosef-b-rava» g) :
    (∀ x, f x ↔ g x) ↔ (f .buyer ↔ g .buyer) := by
  constructor
  · exact fun h => h _
  · intro h x
    cases x <;> simp [a.2.1,a.2.2,b.2.1,b.2.2,h]

end Talmud.BuyerSilence
