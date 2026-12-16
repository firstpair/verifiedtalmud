import VerifiedTalmud.Catalog
/-! 116b:3. The Hebrew citation gives the children of Israel as addressees. Restrict the domain to the two populations being compared and hold the location outside. It does not follow from this rule. Test the exemption for the principal while varying the agent’s status independently. The following paragraph explicitly distinguishes assistance. -/
namespace Talmud.TheAddresseesOfTheOutsideOfferingRule
open Catalog

def words : List String := ["אמר", "מר", "ועובדי", "כוכבים", "בזמן", "הזה", "רשאין", "לעשות", "כן", "מנא", "ה\"מ", "דת\"ר", "(ויקרא", "יז,", "א)", "דבר", "אל", "בני", "ישראל", "בני", "ישראל", "מצווין", "על", "שחוטי", "חוץ", "ואין", "העובדי", "כוכבים", "מצווין", "על", "שחוטי", "חוץ"]

abbrev applies986 (israel outside : Bool) := israel && outside

theorem textualCase (i : Bool) :
    ((words.drop 15).take 10 = ["דבר", "אל", "בני", "ישראל", "בני", "ישראל", "מצווין", "על", "שחוטי", "חוץ"]) ∧
    (applies986 i true = true ↔ i = true) := by
  refine ⟨by decide, ?_⟩
  cases i <;> decide

theorem consequence (a : Bool) :
    ((words.drop 25).take 7 = ["ואין", "העובדי", "כוכבים", "מצווין", "על", "שחוטי", "חוץ"]) ∧
    (applies986 false true = false ∧ (applies986 a true = applies986 false true ↔ a = false)) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

end Talmud.TheAddresseesOfTheOutsideOfferingRule
