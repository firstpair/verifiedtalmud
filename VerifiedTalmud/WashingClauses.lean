import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.WashingClauses
open Catalog
set_option autoImplicit false

def ordinary (p : Person) (f : Prop) := p=«rava» ∧ f

def attribution4 : List String := ["רב", "יהודה", "ורבה", "בר", "אבוה", "דאמרי", "תרוייהו", "כיצד", "תני", "מרחיצין", "את", "הקטן", "בין", "לפני", "מילה", "בין", "לאחר", "מילה", "כיצד", "מזלפין", "עליו", "ביד", "אבל", "לא", "בכלי"]

def participant (p : Person) : Bool :=
  if p = «rabbah-b-avuha» then decide ((attribution4.drop 2).take 3 = ["ורבה", "בר", "אבוה"]) else
  false

theorem readings (f : Prop) : (participant «rabbah-b-avuha» = true) ∧
    ((ordinary «rava» f ∧ ¬ordinary «rav-yehudah-b-yechezkel» f) ↔ f) := by
  refine ⟨by decide, ?_⟩
  have distinct : «rava» ≠ «rav-yehudah-b-yechezkel» := by decide
  unfold ordinary at *
  grind

theorem day (f : Prop) (h : ordinary «rava» f) : (participant «rabbah-b-avuha» = true) ∧
    (¬ordinary «rava» (¬f) ∧ ¬ordinary «rav-yehudah-b-yechezkel» (¬f)) := by
  refine ⟨by decide, ?_⟩
  have distinct : «rava» ≠ «rav-yehudah-b-yechezkel» := by decide
  unfold ordinary at *
  grind

end Talmud.WashingClauses
