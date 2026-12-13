import VerifiedTalmud.Catalog
/-! 67b:15. INTERPRETATION Extract the recalled phrases and the two distinct signs from Rabbi Yose ben Dormasqit’s interpretation of Job. -/
namespace Talmud.LeviathanSigns
open Catalog

def words : List String := ["תניא", "ר'", "יוסי", "בן", "דורמסקית", "אומר", "לויתן", "דג", "טהור", "הוא", "שנאמר", "(איוב", "מא,", "ז)", "גאוה", "אפיקי", "מגנים", "(איוב", "מא,", "כב)", "תחתיו", "חדודי", "חרש", "אפיקי", "מגנים", "אלו", "קשקשים", "שבו", "תחתיו", "חדודי", "חרש", "אלו", "סנפירין", "שפורח", "בהן:"]

inductive Sign where | scales | fins deriving DecidableEq
def gloss (p : Person) (s : Sign) :=
  p = «rabbi-yose-b-dormasqit» ∧ match s with
    | .scales => (words.drop 15).take 2 = (words.drop 23).take 2 ∧ words[26]? = some "קשקשים"
    | .fins => (words.drop 20).take 3 = (words.drop 28).take 3 ∧ words[32]? = some "סנפירין"

theorem both (s : Sign) : gloss «rabbi-yose-b-dormasqit» s := by
  cases s <;> unfold gloss <;> decide

def sufficient (p : Person) (kept : Sign → Prop) :=
  ∀ s, kept s ∧ gloss p s

theorem exact (kept : Sign → Prop) :
    sufficient «rabbi-yose-b-dormasqit» kept ↔ kept .scales ∧ kept .fins := by
  constructor
  · exact fun h => ⟨(h _).1,(h _).1⟩
  · intro h s
    exact ⟨by cases s; exact h.1; exact h.2,both s⟩

end Talmud.LeviathanSigns
