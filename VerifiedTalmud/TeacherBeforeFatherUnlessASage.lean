import VerifiedTalmud.Catalog
/-! 33a:8–9. The flags mark that the father is a Sage and that the teacher taught him wisdom. The father brought him into this world, the teacher brings him to the World-to-Come; but a father who is a Sage comes first. The same order applies to burdens and to captivity: the teacher first, unless the father is a Sage. -/
namespace Talmud.TeacherBeforeFatherUnlessASage
open Catalog

def paragraph8 : List String := ["אבדת", "אביו", "ואבדת", "רבו", "של", "רבו", "קודמת", "שאביו", "הביאו", "לעולם", "הזה", "ורבו", "שלמדו", "חכמה", "מביאו", "לחיי", "העולם", "הבא", "ואם", "אביו", "חכם", "של", "אביו", "קודמת"]
def paragraph9 : List String := ["היה", "אביו", "ורבו", "נושאין", "משאוי", "מניח", "את", "של", "רבו", "ואחר", "כך", "מניח", "את", "של", "אביו", "היה", "אביו", "ורבו", "בבית", "השבי", "פודה", "את", "רבו", "ואחר", "כך", "פודה", "את", "אביו", "ואם", "אביו", "חכם", "פודה", "את", "אביו", "ואח\"כ", "פודה", "את", "רבו:"]

def words : List String := paragraph8 ++ paragraph9
abbrev teacherFirst (fatherIsSage taughtWisdom : Bool) : Bool := taughtWisdom && !fatherIsSage

theorem textualCase (s w : Bool) :
    ((words.drop 11).take 7 = ["ורבו", "שלמדו", "חכמה", "מביאו", "לחיי", "העולם", "הבא"]) ∧
    (teacherFirst s w = true ↔ w = true ∧ s = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> cases w <;> decide

theorem consequence (w : Bool) :
    ((words.drop 44).take 8 = ["פודה", "את", "רבו", "ואחר", "כך", "פודה", "את", "אביו"]) ∧
    (teacherFirst true w = false) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

end Talmud.TeacherBeforeFatherUnlessASage
