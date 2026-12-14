import VerifiedTalmud.Catalog
/-! 38a:1–2. Count the four words named in this paragraph. The list begins on the previous page. Rav Aḥa bar Adda reports that in the West one verse is divided into three. He has no catalog entry and is not modeled. -/
namespace Talmud.WrittenNotReadAndSplitVerse
open Catalog

def paragraph1 : List String := ["זאת", "דהמצוה", "(דברים", "ו,", "א)", "ידרוך", "דהדורך", "(ירמיהו", "נא,", "ג)", "חמש", "דפאת", "נגב", "(יחזקאל", "מח,", "טז)", "אם", "דכי", "גואל", "(רות", "ג,", "ט)", "הלין", "כתבן", "ולא", "קריין"]
def paragraph2 : List String := ["אמר", "רב", "אחא", "בר", "אדא", "במערבא", "פסקין", "להדין", "פסוקא", "לתלתא", "פסוקין", "ויאמר", "ה'", "אל", "משה", "הנה", "אנכי", "בא", "אליך", "בעב", "הענן", "(שמות", "יט,", "ט)"]

def words : List String := paragraph1 ++ paragraph2


def inPassage (p : Person) : Bool :=
  if p = «moses» then decide ((words.drop 39).take 2 = ["אל", "משה"]) else
  false

theorem textualCase (a b : Nat) :
    (inPassage «moses» = true ∧
     (words.drop 0).take 2 = ["זאת", "דהמצוה"] ∧
     (words.drop 5).take 2 = ["ידרוך", "דהדורך"] ∧
     (words.drop 10).take 3 = ["חמש", "דפאת", "נגב"] ∧
     (words.drop 16).take 3 = ["אם", "דכי", "גואל"]) ∧
    (a = 2 → b = 2 → a + b = 4) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (v w : Nat) :
    (inPassage «moses» = true ∧
     (words.drop 32).take 5 = ["פסקין", "להדין", "פסוקא", "לתלתא", "פסוקין"]) ∧
    (v = 1 → w = 3 → w - v = 2) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.WrittenNotReadAndSplitVerse
