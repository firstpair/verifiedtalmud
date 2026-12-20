import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 23b:2–3. Rava’s earlier example finishes the subject. Compare Shmuel bar Abba’s account of Yoḥanan with Taḥlifa bar Shmuel’s distinction about an interpreter. Test only removal of the twenty-one-verse barrier. Hold the subject unfinished. The number in the story is an instance of an exception, without settling any other minimum. -/
namespace Talmud.TenVersesWithAnInterpreter
open Catalog

def paragraph2 : List String := ["מתקיף", "לה", "רבא", "והרי", "(ירמיהו", "ז,", "כא)", "עולותיכם", "ספו", "דלא", "הויין", "עשרין", "וחד", "וקרינן", "שאני", "התם", "דסליק", "עניינא"]
def paragraph3 : List String := ["והיכא", "דלא", "סליק", "עניינא", "לא", "והאמר", "רב", "שמואל", "בר", "אבא", "זמנין", "סגיאין", "הוה", "קאימנא", "קמיה", "דר'", "יוחנן", "וכי", "הוה", "קרינן", "עשרה", "פסוקי", "אמר", "לן", "אפסיקו", "מקום", "שיש", "תורגמן", "שאני", "דתני", "רב", "תחליפא", "בר", "שמואל", "לא", "שנו", "אלא", "במקום", "שאין", "תורגמן", "אבל", "מקום", "שיש", "תורגמן", "פוסק:"]
def words : List String := paragraph2 ++ paragraph3

abbrev noBarrier (n : Nat) (finished translated : Bool) :=
  21 ≤ n ∨ finished = true ∨ translated = true

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 0).take 3 = ["מתקיף", "לה", "רבא"]) else
  if p = «rav-shmuel-b-abba» then decide ((words.drop 24).take 4 = ["רב", "שמואל", "בר", "אבא"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 34).take 1 = ["יוחנן"]) else
  if p = «rav-tahlifa-b-shmuel» then decide ((words.drop 48).take 4 = ["רב", "תחליפא", "בר", "שמואל"]) else
  false

theorem twoExceptions (t : Bool) :
    (inPassage «rava» = true ∧
     inPassage «rav-shmuel-b-abba» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rav-tahlifa-b-shmuel» = true ∧
     (words.drop 9).take 9 = ["דלא", "הויין", "עשרין", "וחד", "וקרינן", "שאני", "התם", "דסליק", "עניינא"] ∧
     (words.drop 35).take 8 = ["וכי", "הוה", "קרינן", "עשרה", "פסוקי", "אמר", "לן", "אפסיקו"] ∧
     (words.drop 48).take 4 = ["רב", "תחליפא", "בר", "שמואל"]) ∧
    ((noBarrier 10 false t ↔ t = true) ∧ noBarrier 10 true t) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

theorem belowTheThreshold (n : Nat) :
    (inPassage «rav-tahlifa-b-shmuel» = true ∧
     (words.drop 11).take 2 = ["עשרין", "וחד"] ∧
     (words.drop 52).take 11 = ["לא", "שנו", "אלא", "במקום", "שאין", "תורגמן", "אבל", "מקום", "שיש", "תורגמן", "פוסק:"]) ∧
    ((noBarrier n false true ∧ ¬noBarrier n false false) ↔ n < 21) := by
  refine ⟨by decide, ?_⟩
  simp [noBarrier]

end Talmud.TenVersesWithAnInterpreter
