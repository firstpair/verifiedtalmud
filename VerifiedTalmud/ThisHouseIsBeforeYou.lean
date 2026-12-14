import VerifiedTalmud.Catalog
/-! 49b:1. The first flag marks agreeing to guard, the second saying only “this house is before you”; such a person is not even an unpaid bailee. The first flag marks that the incident happened, the second that the merchant retracted a sale; the speaker reports that the incident never occurred, so the curse is not in question. The Sages named in the English for this exchange are not written in this paragraph and are not linked. -/
namespace Talmud.ThisHouseIsBeforeYou
open Catalog

def words : List String := ["אמרי", "ליה", "לא", "אמר", "לי", "ליהוו", "הנך", "זוזי", "בפקדון", "גבך", "דהא", "חשכה", "לי", "אמרי", "ליה", "הא", "ביתא", "קמך", "אותבינהו", "בביתא", "ואיגנוב", "אתא", "לקמיה", "דרבא", "אמר", "ליה", "כל", "הא", "ביתא", "קמך", "לא", "מיבעיא", "שומר", "שכר", "דלא", "הוי", "אלא", "אפילו", "שומר", "חנם", "נמי", "לא", "הוי", "אמרי", "ליה", "והא", "אמרו", "[ליה]", "רבנן", "לרבא", "איבעי", "ליה", "לקבולי", "עליה", "מי", "שפרע", "ואמר", "לי", "לא", "היו", "דברים", "מעולם:"]

abbrev bailee (agreedToGuard saidHouseBeforeYou : Bool) := agreedToGuard && !saidHouseBeforeYou
abbrev curseApplies (incidentHappened retractedSale : Bool) := incidentHappened && retractedSale

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 22).take 2 = ["לקמיה", "דרבא"]) else
  false

theorem textualCase (a : Bool) :
    (inPassage «rava» = true ∧
     (words.drop 26).take 10 = ["כל", "הא", "ביתא", "קמך", "לא", "מיבעיא", "שומר", "שכר", "דלא", "הוי"]) ∧
    (bailee a true = false ∧ bailee true false = true) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

theorem consequence (r : Bool) :
    (inPassage «rava» = true ∧
     (words.drop 56).take 5 = ["ואמר", "לי", "לא", "היו", "דברים"]) ∧
    (curseApplies false r = false ∧ curseApplies true true = true) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

end Talmud.ThisHouseIsBeforeYou
