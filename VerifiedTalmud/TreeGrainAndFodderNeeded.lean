import VerifiedTalmud.Catalog
/-! 20b:13–15. The first flag marks produce that loses by being left in the ground. With no loss and no visible gain, the buyer may still leave it standing. A tree, standing grain and fodder are each needed, since each could have been thought a case of agreement. -/
namespace Talmud.TreeGrainAndFodderNeeded
open Catalog

def paragraph13 : List String := ["וצריכא", "דאי", "אשמעינן", "אילן", "בהא", "קאמר", "רבי", "מאיר", "כיון", "דלא", "פסיד", "משהי", "ליה", "אבל", "האי", "דכי", "משהי", "לה", "פסיד", "אימא", "מודי", "ליה", "לר'", "יהודה"]
def paragraph14 : List String := ["ואי", "אשמעינן", "בהני", "תרתי", "משום", "דלא", "ידיע", "שבחייהו", "אבל", "שחת", "דידיע", "שבחייהו", "אימא", "מודי", "ליה", "לר'", "מאיר"]
def paragraph15 : List String := ["ואי", "אשמעינן", "בהא", "בהא", "קאמר", "ר'", "מאיר", "אבל", "בהנך", "אימא", "מודי", "ליה", "לרבי", "יהודה", "צריכא"]

def words : List String := paragraph13 ++ paragraph14 ++ paragraph15
abbrev mightKeep (losesByWaiting gainVisible : Bool) := !losesByWaiting || gainVisible

def inPassage (p : Person) : Bool :=
  if p = «rabbi-meir» then decide ((words.drop 6).take 2 = ["רבי", "מאיר"]) else
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 53).take 2 = ["לרבי", "יהודה"]) else
  false

theorem textualCase (l : Bool) :
    (inPassage «rabbi-meir» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 8).take 5 = ["כיון", "דלא", "פסיד", "משהי", "ליה"]) ∧
    (mightKeep l false = true ↔ l = false) := by
  refine ⟨by decide, ?_⟩
  cases l <;> decide

theorem consequence (tree grain fodder : Nat) :
    (inPassage «rabbi-meir» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 50).take 6 = ["אימא", "מודי", "ליה", "לרבי", "יהודה", "צריכא"]) ∧
    (tree = 1 → grain = 1 → fodder = 1 → tree + grain + fodder = 3) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.TreeGrainAndFodderNeeded
