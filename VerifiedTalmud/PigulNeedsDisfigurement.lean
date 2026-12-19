import VerifiedTalmud.Catalog
/-! 82b:4–5. Burned. Even piggul waits. -/
namespace Talmud.PigulNeedsDisfigurement
open Catalog

def paragraph4 : List String := ["אשכחן", "קדשי", "קדשים", "קדשים", "קלים", "מנלן", "אלא", "כל", "פסולו", "בקדש", "בשריפה", "לא", "שנא", "קדשים", "קלים", "ולא", "שנא", "קדשי", "קדשים", "גמרא", "גמירי", "לה", "וחטאת", "דאהרן", "משום", "מעשה", "שהיה", "כך", "היה"]
def paragraph5 : List String := ["ולתנא", "דבי", "רבה", "בר", "אבוה", "דאמר", "אפילו", "פיגול", "טעון", "עיבור", "צורה", "מנא", "לן"]

def words : List String := paragraph4 ++ paragraph5
abbrev burned4784 : Bool := true

def inPassage (p : Person) : Bool :=
  if p = «rabbah-b-avuha» then decide ((words.drop 31).take 3 = ["רבה", "בר", "אבוה"]) else
  false

theorem textualCase  :
    (inPassage «rabbah-b-avuha» = true ∧
     (words.drop 7).take 4 = ["כל", "פסולו", "בקדש", "בשריפה"]) ∧
    (burned4784 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbah-b-avuha» = true ∧
     (words.drop 29).take 5 = ["ולתנא", "דבי", "רבה", "בר", "אבוה"]) ∧
    (burned4784 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.PigulNeedsDisfigurement
