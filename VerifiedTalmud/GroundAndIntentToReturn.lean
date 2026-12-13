import VerifiedTalmud.Catalog
/-! 38b:4. In this version of Abaye’s view the intent to return the pot affects the answer precisely when it has been placed on the ground. Among the two locations in the inference, holding the pot suffices regardless of intention. The later questions about other locations remain open. -/
namespace Talmud.GroundAndIntentToReturn
open Catalog

def words : List String := ["איכא", "דאמרי", "אמר", "חזקיה", "משמיה", "דאביי", "הא", "דאמרת", "על", "גבי", "קרקע", "אסור", "לא", "אמרן", "אלא", "שאין", "דעתו", "להחזיר", "אבל", "דעתו", "להחזיר", "מותר", "מכלל", "שבעודן", "בידו", "אע\"פ", "שאין", "דעתו", "להחזיר", "מותר", "בעי", "ר'", "ירמיה", "תלאן", "במקל", "מהו", "הניחן", "על", "גבי", "מטה", "מהו", "בעי", "רב", "אשי", "פינן", "ממיחם", "למיחם", "מהו", "תיקו:"]

def permitted (ground intends : Bool) := !ground || intends

def inPassage (p : Person) : Bool :=
  if p = «abaye» then decide ((words.drop 5).take 1 = ["דאביי"]) else
  false

theorem textualCase (g : Bool) :
    (inPassage «abaye» = true ∧
     (words.drop 8).take 10 = ["על", "גבי", "קרקע", "אסור", "לא", "אמרן", "אלא", "שאין", "דעתו", "להחזיר"] ∧
     (words.drop 18).take 4 = ["אבל", "דעתו", "להחזיר", "מותר"]) ∧
    (permitted g true ≠ permitted g false ↔ g = true) := by
  refine ⟨by decide, ?_⟩
  cases g <;> decide

theorem consequence (i : Bool) :
    (inPassage «abaye» = true ∧
     (words.drop 22).take 8 = ["מכלל", "שבעודן", "בידו", "אע\"פ", "שאין", "דעתו", "להחזיר", "מותר"]) ∧
    (permitted false i = true ∧ (permitted true i = true ↔ i = true)) := by
  refine ⟨by decide, ?_⟩
  cases i <;> decide

end Talmud.GroundAndIntentToReturn
