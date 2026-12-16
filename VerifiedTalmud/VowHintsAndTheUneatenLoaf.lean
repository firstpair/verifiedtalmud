import VerifiedTalmud.Catalog
/-! 3b:4–5. The Western report contrasts the doubled language of vowing with the inclusive wording about speech. Assume a binding undertaking to eat and evaluate at the end of its term. -/
namespace Talmud.VowHintsAndTheUneatenLoaf
open Catalog

def paragraph4 : List String := ["במערבא", "אמרי", "אית", "תנא", "דמפיק", "ליה", "לידות", "מן", "לנדור", "נדר", "ואית", "תנא", "דמפיק", "ליה", "מן", "(במדבר", "ל", "ג)", "כל", "היוצא", "מפיו", "יעשה"]
def paragraph5 : List String := ["אמר", "מר", "ומה", "נדרים", "עובר", "(במדבר", "ל", "ג)", "בבל", "יחל", "ובל", "תאחר", "בשלמא", "בל", "יחל", "דנדרים", "משכחת", "לה", "כגון", "דאמר", "ככר", "זו", "אוכל", "ולא", "אכלה", "עובר", "משום", "בל", "יחל", "דברו"]

def words : List String := paragraph4 ++ paragraph5
abbrev broken131 (pledged eaten : Bool) := pledged && !eaten

theorem textualCase  :
    ((words.drop 8).take 2 = ["לנדור", "נדר"] ∧
     (words.drop 18).take 4 = ["כל", "היוצא", "מפיו", "יעשה"]) ∧
    ((paragraph4.drop 8).take 2 = ["לנדור","נדר"] ∧ paragraph4.drop 18 = ["כל","היוצא","מפיו","יעשה"]) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (e : Bool) :
    ((words.drop 42).take 5 = ["ככר", "זו", "אוכל", "ולא", "אכלה"] ∧
     (words.drop 47).take 5 = ["עובר", "משום", "בל", "יחל", "דברו"]) ∧
    (broken131 true e = true ↔ e = false) := by
  refine ⟨by decide, ?_⟩
  cases e <;> decide

end Talmud.VowHintsAndTheUneatenLoaf
