import VerifiedTalmud.Catalog
/-! 106b:15–16. They could reason, but their conclusions did not accord with the halakha. Mar Zutra, who objects, has namesakes and is not linked. The flag marks that he had forgotten it. -/
namespace Talmud.DoegAndAhitophelLearning
open Catalog

def paragraph15 : List String := ["אמר", "רב", "משרשיא", "דואג", "ואחיתופל", "לא", "[הוו]", "סברי", "שמעתא", "מתקיף", "לה", "מר", "זוטרא", "מאן", "דכתיב", "ביה", "איה", "סופר", "איה", "שוקל", "איה", "סופר", "את", "המגדלים", "ואת", "אמרת", "לא", "הוו", "סברי", "שמעתא", "אלא", "דלא", "הוה", "סלקא", "להו", "שמעתא", "אליבא", "דהלכתא", "דכתיב", "(תהלים", "כה,", "יד)", "סוד", "ה'", "ליראיו"]
def paragraph16 : List String := ["א\"ר", "אמי", "לא", "מת", "דואג", "עד", "ששכח", "תלמודו", "שנא'", "(משלי", "ה,", "כג)", "הוא", "ימות", "באין", "מוסר", "וברוב", "אולתו", "ישגה", "רב", "(אשי)", "אמר", "נצטרע", "שנאמר", "(תהלים", "עג,", "כז)", "הצמתה", "כל", "זונה", "ממך"]

def words : List String := paragraph15 ++ paragraph16
abbrev mastered (reasoned reachedHalakha : Bool) := reasoned && reachedHalakha
abbrev diedBefore (forgot : Bool) := !forgot

def inPassage (p : Person) : Bool :=
  if p = «rav-mesharshiya» then decide ((words.drop 0).take 3 = ["אמר", "רב", "משרשיא"]) else
  if p = «doeg» then decide ((words.drop 3).take 2 = ["דואג", "ואחיתופל"]) else
  if p = «achitofel» then decide ((words.drop 4).take 2 = ["ואחיתופל", "לא"]) else
  if p = «rabbi-ammi» then decide ((words.drop 46).take 4 = ["אמי", "לא", "מת", "דואג"]) else
  false

theorem textualCase (h : Bool) :
    (inPassage «rav-mesharshiya» = true ∧
     inPassage «doeg» = true ∧
     inPassage «achitofel» = true ∧
     inPassage «rabbi-ammi» = true ∧
     (words.drop 31).take 7 = ["דלא", "הוה", "סלקא", "להו", "שמעתא", "אליבא", "דהלכתא"]) ∧
    (mastered true h = h) := by
  refine ⟨by decide, ?_⟩
  cases h <;> decide

theorem consequence (f : Bool) :
    (inPassage «rav-mesharshiya» = true ∧
     inPassage «doeg» = true ∧
     inPassage «achitofel» = true ∧
     inPassage «rabbi-ammi» = true ∧
     (words.drop 47).take 6 = ["לא", "מת", "דואג", "עד", "ששכח", "תלמודו"]) ∧
    (diedBefore f = false ↔ f = true) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

end Talmud.DoegAndAhitophelLearning
