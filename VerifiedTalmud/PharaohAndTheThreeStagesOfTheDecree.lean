import VerifiedTalmud.Catalog
/-! 12a:8. Count the initial marker and both occurrences of the transition often translated as finally. In the account they form three stages despite using only two distinct markers. The final four consonantal words reproduce the interpretation given before the enumeration. The account thus ends by returning to the extension of the decree to Pharaoh’s own people. -/
namespace Talmud.PharaohAndTheThreeStagesOfTheDecree
open Catalog

def words : List String := ["(שמות", "א,", "כב)", "ויצו", "פרעה", "לכל", "עמו", "א\"ר", "יוסי", "בר'", "חנינא", "אף", "על", "עמו", "גזר", "ואמר", "ר\"י", "בר'", "חנינא", "שלש", "גזירות", "גזר", "בתחילה", "אם", "בן", "הוא", "והמתן", "אותו", "ולבסוף", "כל", "הבן", "הילוד", "היאורה", "תשליכוהו", "ולבסוף", "אף", "על", "עמו", "גזר"]

def letters (s : String) := s.toList.filter fun c => decide (1488 ≤ c.toNat ∧ c.toNat ≤ 1514)
def sequence := (words.drop 22).map letters
def stages := sequence.filter (fun w => w == "בתחילה".toList || w == "ולבסוף".toList)

def inPassage (p : Person) : Bool :=
  if p = «pharaoh» then decide ((words.drop 4).take 1 = ["פרעה"]) else
  if p = «rabbi-yose-b-chanina» then decide ((words.drop 8).take 3 = ["יוסי", "בר'", "חנינא"]) else
  false

theorem textualCase  :
    (inPassage «pharaoh» = true ∧
     inPassage «rabbi-yose-b-chanina» = true ∧
     (words.drop 19).take 3 = ["שלש", "גזירות", "גזר"] ∧
     (words.drop 22).take 1 = ["בתחילה"] ∧
     (words.drop 34).take 5 = ["ולבסוף", "אף", "על", "עמו", "גזר"]) ∧
    (stages.length = 3 ∧ stages.eraseDups.length = 2 ∧ stages[1]? = stages[2]?) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «pharaoh» = true ∧
     inPassage «rabbi-yose-b-chanina» = true ∧
     (words.drop 3).take 4 = ["ויצו", "פרעה", "לכל", "עמו"] ∧
     (words.drop 11).take 4 = ["אף", "על", "עמו", "גזר"] ∧
     (words.drop 34).take 5 = ["ולבסוף", "אף", "על", "עמו", "גזר"]) ∧
    ((sequence.drop (sequence.length - 4)) = ((words.drop 11).take 4).map letters ∧ (words.map letters).count "עמו".toList = 3) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.PharaohAndTheThreeStagesOfTheDecree
