import VerifiedTalmud.Catalog
/-! 39b:7–8. The second flag covers the listed acts of pulling out hair. Compare single methods only. The final shaving needs a razor while the prohibition extends to either method. -/
namespace Talmud.BreadthOfRemovalAndTheFinalShaving
open Catalog

def paragraph7 : List String := ["תניא", "אידך", "תער", "אין", "לי", "אלא", "תער", "תלש", "מירט", "סיפסף", "כל", "שהוא", "מנין", "ת\"ל", "(במדבר", "ו,", "ה)", "לא", "יעבור", "על", "ראשו", "ומאחר", "שסופינו", "לרבות", "כל", "דבר", "מה", "ת\"ל", "תער", "לא", "יעבור", "על", "ראשו"]
def paragraph8 : List String := ["לפי", "שלא", "למדנו", "לתגלחת", "האחרונה", "שיהיה", "בתער", "ללמדו", "ממצורע", "אי", "אפשר"]

def words : List String := paragraph7 ++ paragraph8
abbrev duringVow (razor otherRemoval : Bool) := razor || otherRemoval
abbrev finalInstrument (razor otherRemoval : Bool) := razor && !otherRemoval

theorem textualCase (p : Bool) :
    ((words.drop 2).take 11 = ["תער", "אין", "לי", "אלא", "תער", "תלש", "מירט", "סיפסף", "כל", "שהוא", "מנין"] ∧
     (words.drop 17).take 4 = ["לא", "יעבור", "על", "ראשו"]) ∧
    (duringVow false p = true ↔ p = true) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

theorem consequence (r : Bool) :
    ((words.drop 26).take 7 = ["מה", "ת\"ל", "תער", "לא", "יעבור", "על", "ראשו"] ∧
     (words.drop 33).take 7 = ["לפי", "שלא", "למדנו", "לתגלחת", "האחרונה", "שיהיה", "בתער"]) ∧
    (duringVow r (!r) = true ∧ finalInstrument r (!r) = r) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

end Talmud.BreadthOfRemovalAndTheFinalShaving
