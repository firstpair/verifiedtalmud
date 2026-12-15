import VerifiedTalmud.Catalog
/-! 69b:7. Assume the stated one-third threshold before the first omer. Keep Rabbi Shimon ben Pazi’s first branch conditional. The second branch follows the increase after replanting. The question remains open here. -/
namespace Talmud.ReplantingAcrossTheOmer
open Catalog

def words : List String := ["בעי", "ר\"ש", "בן", "פזי", "שיבולת", "שהביאה", "שליש", "קודם", "לעומר", "ועקרה", "ושתלה", "לאחר", "העומר", "והוסיפה", "מהו", "בתר", "עיקר", "אזלינן", "ושרייה", "עומר", "או", "דלמא", "בתר", "תוספת", "אזלינן", "ועד", "שיבא", "עומר", "הבא"]

abbrev available (followGrowth originalCleared nextOmer : Bool) := if followGrowth then nextOmer else originalCleared

def inPassage (p : Person) : Bool :=
  if p = «rabbi-shimon-b-pazzi» then decide ((words.drop 1).take 3 = ["ר\"ש", "בן", "פזי"]) else
  false

theorem textualCase (n : Bool) :
    (inPassage «rabbi-shimon-b-pazzi» = true ∧
     (words.drop 0).take 4 = ["בעי", "ר\"ש", "בן", "פזי"] ∧
     (words.drop 4).take 5 = ["שיבולת", "שהביאה", "שליש", "קודם", "לעומר"] ∧
     (words.drop 15).take 5 = ["בתר", "עיקר", "אזלינן", "ושרייה", "עומר"]) ∧
    (available false true n = true) := by
  refine ⟨by decide, ?_⟩
  cases n <;> decide

theorem consequence (n : Bool) :
    (inPassage «rabbi-shimon-b-pazzi» = true ∧
     (words.drop 20).take 9 = ["או", "דלמא", "בתר", "תוספת", "אזלינן", "ועד", "שיבא", "עומר", "הבא"]) ∧
    (available true true n ≠ available false true n ↔ n = false) := by
  refine ⟨by decide, ?_⟩
  cases n <;> decide

end Talmud.ReplantingAcrossTheOmer
