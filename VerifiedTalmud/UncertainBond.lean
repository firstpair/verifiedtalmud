import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.UncertainBond
open Catalog
set_option autoImplicit false

/- Under Abaye's uncertainty, model possible obligation by OR
   and uncontested eligibility by AND across the two trigger rules. -/
def unresolved (p : Person) (death marriage : Prop) :=
  p = «abaye» ∧ (death ∨ marriage) ∧ ¬(death ∧ marriage)

def attribution2 : List String := ["גמ׳", "אמר", "עיפה", "מאי", "טעמא", "דרבי", "אלעזר", "הואיל", "ועמדה", "עליו", "שעה", "אחת", "באיסורא", "אמרו", "ליה", "רבנן", "לעיפה", "אי", "הכי", "חליצה", "נמי", "לא", "תיבעי"]
def attribution5 : List String := ["רבא", "אמר", "לעולם", "פשיטא", "לרבי", "אלעזר", "דמיתה", "מפלת", "ומיהו", "הכל", "בקיאין", "בגירושין", "ואין", "הכל", "בקיאין", "בחזרה"]

def participant (p : Person) : Bool :=
  if p = «eifa» then decide ((attribution2.drop 1).take 2 = ["אמר", "עיפה"]) else
  if p = «rabbi-elazar-b-shamua» then decide ((attribution2.drop 3).take 4 = ["מאי", "טעמא", "דרבי", "אלעזר"]) else
  if p = «rava» then decide ((attribution5.drop 0).take 2 = ["רבא", "אמר"]) else
  false

theorem exact (d m : Prop) :
    (participant «eifa» = true ∧
     participant «rabbi-elazar-b-shamua» = true ∧
     participant «rava» = true) ∧
    (unresolved «abaye» d m ↔ ¬(d ↔ m)) := by
  refine ⟨by decide, ?_⟩
  unfold unresolved
  grind

theorem ambiguous (f : Prop → Prop) :
    (participant «eifa» = true ∧
     participant «rabbi-elazar-b-shamua» = true ∧
     participant «rava» = true) ∧
    (¬∀ d m, unresolved «abaye» d m → (d ↔ f True)) := by
  refine ⟨by decide, ?_⟩
  intro h
  have a := h True False (by simp [unresolved])
  have b := h False True (by simp [unresolved])
  simp at a b
  exact b a

end Talmud.UncertainBond
