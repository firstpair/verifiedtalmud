import VerifiedTalmud.Catalog
/-! 22a:11. Index the mishna’s stated suspicions as premises of its argument. Vary the animal and seclusion premises independently. This analyzes its categories without asserting the suspicions about any population. Holding the first two premises fixed, isolate the separate reason the passage gives for a man’s seclusion. -/
namespace Talmud.ThreePrecautionsAtTheInn
open Catalog

def words : List String := ["מתני׳", "אין", "מעמידין", "בהמה", "בפונדקאות", "של", "עובדי", "כוכבים", "מפני", "שחשודין", "על", "הרביעה", "ולא", "תתייחד", "אשה", "עמהן", "מפני", "שחשודין", "על", "העריות", "ולא", "יתייחד", "אדם", "עמהן", "מפני", "שחשודין", "על", "שפיכות", "דמים:", "גמ׳"]

inductive Setting where
  | animal | woman | man
  deriving DecidableEq
def restricted (animalRisk sexualRisk lethalRisk : Bool) : Setting → Bool
  | .animal => animalRisk
  | .woman => sexualRisk
  | .man => lethalRisk

theorem textualCase (a s l : Bool) :
    ((words.drop 1).take 7 = ["אין", "מעמידין", "בהמה", "בפונדקאות", "של", "עובדי", "כוכבים"] ∧
     (words.drop 8).take 4 = ["מפני", "שחשודין", "על", "הרביעה"] ∧
     (words.drop 12).take 8 = ["ולא", "תתייחד", "אשה", "עמהן", "מפני", "שחשודין", "על", "העריות"]) ∧
    (restricted a s l .animal ≠ restricted a s l .woman ↔ a ≠ s) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases s <;> cases l <;> decide

theorem consequence (a s : Bool) (k : Setting) :
    ((words.drop 20).take 9 = ["ולא", "יתייחד", "אדם", "עמהן", "מפני", "שחשודין", "על", "שפיכות", "דמים:"]) ∧
    (restricted a s true k ≠ restricted a s false k ↔ k = .man) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases s <;> cases k <;> decide

end Talmud.ThreePrecautionsAtTheInn
