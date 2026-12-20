import VerifiedTalmud.Catalog
/-! 67b:10. The role test applies independently of the disputed start of garment impurity. A non-escort fails it at every stage. For the actual escort order leaving Jerusalem, arrival at the cliff and casting down. Under Rabbi Yehuda, Rabbi Yosei and Rabbi Shimon respectively, the two intervals of disagreement are disjoint and exhaust the gap. -/
namespace Talmud.SenderAndMessenger
open Catalog

def words : List String := ["אימתי", "מטמא", "בגדים", "ת\"ר", "המשלח", "מטמא", "בגדים", "ואין", "השולח", "את", "המשלח", "מטמא", "בגדים"]
def context67bp11 : List String := ["יכול", "משיצא", "חוץ", "לחומת", "עזרה", "ת\"ל", "המשלח", "אי", "המשלח", "יכול", "עד", "שיגיע", "לצוק", "תלמוד", "לומר", "והמשלח", "הא", "כיצד", "משיצא", "חוץ", "לחומת", "ירושלים", "דברי", "ר'", "יהודה"]
def context67bp12 : List String := ["רבי", "יוסי", "אומר", "עזאזל", "וכבס", "עד", "שהגיע", "לצוק", "ר'", "שמעון", "אומר", "(ויקרא", "טז,", "כו)", "והמשלח", "את", "השעיר", "לעזאזל", "יכבס", "בגדיו", "זורקו", "בבת", "ראש", "ומטמא", "בגדים"]


def affected (leads : Bool) (stage threshold : Nat) : Bool :=
  leads && decide (threshold ≤ stage)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((context67bp11.drop 24).take 1 = ["יהודה"]) else
  if p = «rabbi-yose-b-chalafta» then decide ((context67bp12.drop 0).take 2 = ["רבי", "יוסי"]) else
  if p = «shimon-bar-yochai» then decide ((context67bp12.drop 9).take 2 = ["שמעון", "אומר"]) else
  false

theorem onlyTheEscort (n t : Nat) :
    ((words.drop 7).take 6 = ["ואין", "השולח", "את", "המשלח", "מטמא", "בגדים"]) ∧
    (affected false n t = false ∧ (affected true n t = true ↔ t ≤ n)) := by
  refine ⟨by decide, ?_⟩
  simp [affected]

theorem milestones (city cliff castAt n : Nat) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «rabbi-yose-b-chalafta» = true ∧
     inPassage «shimon-bar-yochai» = true ∧
     (context67bp11.drop 18).take 4 = ["משיצא", "חוץ", "לחומת", "ירושלים"] ∧
     (context67bp12.drop 5).take 3 = ["עד", "שהגיע", "לצוק"] ∧
     (context67bp12.drop 20).take 3 = ["זורקו", "בבת", "ראש"] ∧
     (words.drop 4).take 3 = ["המשלח", "מטמא", "בגדים"]) ∧
    (city ≤ cliff → cliff ≤ castAt → ((affected true n city ≠ affected true n cliff ∨ affected true n cliff ≠ affected true n castAt) ↔ city ≤ n ∧ n < castAt)) := by
  refine ⟨by decide, ?_⟩
  simp [affected] <;> omega

end Talmud.SenderAndMessenger
