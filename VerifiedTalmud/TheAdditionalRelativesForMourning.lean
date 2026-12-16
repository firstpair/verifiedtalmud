import VerifiedTalmud.Catalog
/-! 20b:9. The shared list includes wife, parents, children and specified siblings. We test the implication on siblings where the two lists differ. The additions cover siblings related only through the mother and married sisters through either parent. -/
namespace Talmud.TheAdditionalRelativesForMourning
open Catalog

def words : List String := ["ת\"ר", "כל", "האמור", "בפרשת", "כהנים", "שכהן", "מיטמא", "להן", "אבל", "מתאבל", "עליהן", "ואלו", "הן", "אשתו", "אביו", "ואמו", "אחיו", "ואחותו", "בנו", "ובתו", "הוסיפו", "עליהן", "אחיו", "ואחותו", "הבתולה", "מאמו", "ואחותו", "נשואה", "בין", "מאביו", "בין", "מאמו"]

abbrev priest736 (paternal sister married : Bool) := paternal && !(sister && married)
abbrev mourn736 (paternal maternal : Bool) := paternal || maternal

theorem textualCase (p s w m : Bool) :
    ((words.drop 1).take 10 = ["כל", "האמור", "בפרשת", "כהנים", "שכהן", "מיטמא", "להן", "אבל", "מתאבל", "עליהן"]) ∧
    (priest736 p s w = true → mourn736 p m = true) := by
  refine ⟨by decide, ?_⟩
  cases p <;> cases s <;> cases w <;> cases m <;> decide

theorem consequence (p m s w : Bool) :
    ((words.drop 20).take 12 = ["הוסיפו", "עליהן", "אחיו", "ואחותו", "הבתולה", "מאמו", "ואחותו", "נשואה", "בין", "מאביו", "בין", "מאמו"]) ∧
    ((mourn736 p m = true ∧ priest736 p s w = false) ↔ (p = false ∧ m = true) ∨ (p = true ∧ s = true ∧ w = true)) := by
  refine ⟨by decide, ?_⟩
  cases p <;> cases m <;> cases s <;> cases w <;> decide

end Talmud.TheAdditionalRelativesForMourning
