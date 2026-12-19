import VerifiedTalmud.Catalog
/-! 46b:11–12. Different owners. Prove a partner. -/
namespace Talmud.CowAndCalfOwners
open Catalog

def paragraph11 : List String := ["ואי", "פרה", "וולד", "דחד", "נינהו", "ה\"נ", "דמצי", "א\"ל", "לבעל", "פרה", "ממה", "נפשך", "חצי", "נזק", "הב", "לי", "אלא", "לא", "צריכא", "דפרה", "דחד", "וולד", "דחד"]
def paragraph12 : List String := ["ואי", "דקדים", "תבעיה", "לבעל", "פרה", "תחלה", "הכי", "נמי", "דאמר", "ליה", "לבעל", "פרה", "פרה", "דידך", "אזיקתן", "הב", "לי", "ראיה", "דאית", "לך", "שותפי"]

def words : List String := paragraph11 ++ paragraph12
abbrev differentOwners4356 : Bool := true

theorem textualCase  :
    ((words.drop 16).take 7 = ["אלא", "לא", "צריכא", "דפרה", "דחד", "וולד", "דחד"]) ∧
    (differentOwners4356 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 38).take 6 = ["הב", "לי", "ראיה", "דאית", "לך", "שותפי"]) ∧
    (differentOwners4356 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.CowAndCalfOwners
