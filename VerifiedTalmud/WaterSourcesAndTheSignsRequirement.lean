import VerifiedTalmud.Catalog
/-! 66b:7–8. Consider creatures still in the water. Pit includes the listed cisterns and caves. Compare the proposed narrow reading with the expansion. False for both location flags denotes seas or rivers. The signs are fins and scales together. -/
namespace Talmud.WaterSourcesAndTheSignsRequirement
open Catalog

def paragraph7 : List String := ["(ויקרא", "יא,", "ט)", "תאכלו", "מכל", "אשר", "במים", "מה", "ת\"ל", "שיכול", "הואיל", "והתיר", "במפורש", "והתיר", "בסתם", "מה", "כשהתיר", "במפורש", "לא", "התיר", "אלא", "בכלים", "אף", "כשהתיר", "בסתם", "לא", "התיר", "אלא", "בכלים", "מנין", "לרבות", "בורות", "שיחין", "ומערות", "ששוחה", "ושותה", "מהן", "ואינו", "נמנע", "ת\"ל", "תאכלו", "מכל", "אשר", "במים"]
def paragraph8 : List String := ["היכן", "התיר", "בכלים", "דכתיב", "את", "זה", "תאכלו", "מכל", "אשר", "במים", "וגו'", "בימים", "ובנחלים", "הוא", "דכי", "אית", "ליה", "אכול", "דלית", "ליה", "לא", "תיכול", "הא", "בכלים", "אע\"ג", "דלית", "ליה", "אכול"]

def words : List String := paragraph7 ++ paragraph8
abbrev permittedSource (vessel pit signs : Bool) := vessel || pit || signs

theorem textualCase (s : Bool) :
    ((words.drop 18).take 4 = ["לא", "התיר", "אלא", "בכלים"] ∧
     (words.drop 29).take 10 = ["מנין", "לרבות", "בורות", "שיחין", "ומערות", "ששוחה", "ושותה", "מהן", "ואינו", "נמנע"]) ∧
    (permittedSource false true s ≠ permittedSource false false s ↔ s = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (s : Bool) :
    ((words.drop 55).take 11 = ["בימים", "ובנחלים", "הוא", "דכי", "אית", "ליה", "אכול", "דלית", "ליה", "לא", "תיכול"] ∧
     (words.drop 66).take 6 = ["הא", "בכלים", "אע\"ג", "דלית", "ליה", "אכול"]) ∧
    (permittedSource true false s ≠ permittedSource false false s ↔ s = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.WaterSourcesAndTheSignsRequirement
