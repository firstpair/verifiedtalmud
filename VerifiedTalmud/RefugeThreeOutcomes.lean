import VerifiedTalmud.Catalog
/-! 10b:13–14. The flag marks an intentional killing. Both kinds go first to a city of refuge. Number the three outcomes listed in the baraita from zero. -/
namespace Talmud.RefugeThreeOutcomes
open Catalog

def paragraph13 : List String := ["והא", "תניא", "ר'", "יוסי", "בר'", "יהודה", "אומר", "בתחלה", "אחד", "שוגג", "ואחד", "מזיד", "מקדימין", "לערי", "מקלט", "וב\"ד", "שולחין", "ומביאין", "אותם", "משם"]
def paragraph14 : List String := ["מי", "שנתחייב", "מיתה", "הרגוהו", "שנאמר", "(דברים", "יט,", "יב)", "ושלחו", "זקני", "עירו", "ולקחו", "אותו", "משם", "ונתנו", "אותו", "ביד", "גואל", "הדם", "ומת", "מי", "שלא", "נתחייב", "פטרוהו", "שנאמר", "(במדבר", "לה,", "כה)", "והצילו", "העדה", "את", "הרוצח", "מיד", "גואל", "הדם", "מי", "שנתחייב", "גלות", "מחזירין", "אותו", "למקומו", "שנא'", "(במדבר", "לה,", "כה)", "והשיבו", "אותו", "העדה", "אל", "עיר", "מקלטו", "אשר", "נס", "שמה"]

def words : List String := paragraph13 ++ paragraph14
abbrev flees (_intentional : Bool) := true

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yose-b-yehudah» then decide ((words.drop 3).take 3 = ["יוסי", "בר'", "יהודה"]) else
  false

theorem textualCase (a b : Bool) :
    (inPassage «rabbi-yose-b-yehudah» = true ∧
     (words.drop 8).take 7 = ["אחד", "שוגג", "ואחד", "מזיד", "מקדימין", "לערי", "מקלט"]) ∧
    (flees a = flees b) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

theorem consequence (v : Nat) :
    (inPassage «rabbi-yose-b-yehudah» = true ∧
     (words.drop 20).take 4 = ["מי", "שנתחייב", "מיתה", "הרגוהו"] ∧
     (words.drop 40).take 4 = ["מי", "שלא", "נתחייב", "פטרוהו"] ∧
     (words.drop 55).take 6 = ["מי", "שנתחייב", "גלות", "מחזירין", "אותו", "למקומו"]) ∧
    (v < 3 → v = 0 ∨ v = 1 ∨ v = 2) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.RefugeThreeOutcomes
