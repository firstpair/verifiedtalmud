import VerifiedTalmud.Catalog
/-! 35b:3. The argument requires warning for the capital clause. Model necessary conditions for the comparison within the passage. Under the proposed Shabbat reading with warning, the competing penalty prevents the stated payment. Use the same circumstances for both clauses. -/
namespace Talmud.WarningAndTheWeekdayInference
open Catalog

def words : List String := ["לא", "ס\"ד", "דכתיב", "(ויקרא", "כד,", "כא)", "ומכה", "בהמה", "ישלמנה", "ומכה", "אדם", "יומת", "היכי", "דמי", "אי", "דלא", "אתרו", "ביה", "מכה", "אדם", "אמאי", "יומת", "אלא", "פשיטא", "דאתרו", "ביה", "ואי", "בשבת", "מכה", "בהמה", "ישלמנה", "אלא", "לאו", "בחול"]

abbrev humanClause (warned : Bool) := warned
abbrev animalClause (warned sabbath : Bool) := !(warned && sabbath)
abbrev fits (w s : Bool) := humanClause w && animalClause w s

theorem textualCase (s : Bool) :
    ((words.drop 14).take 8 = ["אי", "דלא", "אתרו", "ביה", "מכה", "אדם", "אמאי", "יומת"] ∧
     (words.drop 22).take 4 = ["אלא", "פשיטא", "דאתרו", "ביה"]) ∧
    (fits false s = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (w s : Bool) :
    ((words.drop 26).take 8 = ["ואי", "בשבת", "מכה", "בהמה", "ישלמנה", "אלא", "לאו", "בחול"]) ∧
    (fits w s = true ↔ w = true ∧ s = false) := by
  refine ⟨by decide, ?_⟩
  cases w <;> cases s <;> decide

end Talmud.WarningAndTheWeekdayInference
