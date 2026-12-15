import VerifiedTalmud.Catalog
/-! 13b:8–9. Beit Hillel can use the other phrase for the preceding rule. The word outside is then available for inclusion. Beit Shammai derives the additional teaching from the article. Beit Hillel does not use that distinction. -/
namespace Talmud.OutsideAndTheAdditionalLetter
open Catalog

def paragraph8 : List String := ["ובית", "הלל", "נמי", "תיפוק", "להו", "מלאיש", "זר", "אין", "הכי", "נמי", "חוצה", "למה", "לי", "לרבות", "הארוסה"]
def paragraph9 : List String := ["ואידך", "מחוצה", "החוצה", "ואידך", "חוצה", "החוצה", "לא", "משמע", "להו"]

def words : List String := paragraph8 ++ paragraph9
inductive SourceKind where | wholeWord | article deriving DecidableEq
open SourceKind
abbrev supportForBetrothed (hillel : Bool) := if hillel then wholeWord else article

theorem textualCase (h : Bool) :
    ((words.drop 0).take 7 = ["ובית", "הלל", "נמי", "תיפוק", "להו", "מלאיש", "זר"] ∧
     (words.drop 10).take 5 = ["חוצה", "למה", "לי", "לרבות", "הארוסה"]) ∧
    (supportForBetrothed h = wholeWord ↔ h = true) := by
  refine ⟨by decide, ?_⟩
  cases h <;> decide

theorem consequence (h : Bool) :
    ((words.drop 15).take 9 = ["ואידך", "מחוצה", "החוצה", "ואידך", "חוצה", "החוצה", "לא", "משמע", "להו"]) ∧
    (supportForBetrothed h ≠ supportForBetrothed (!h) ∧ (supportForBetrothed h = article ↔ h = false)) := by
  refine ⟨by decide, ?_⟩
  cases h <;> decide

end Talmud.OutsideAndTheAdditionalLetter
