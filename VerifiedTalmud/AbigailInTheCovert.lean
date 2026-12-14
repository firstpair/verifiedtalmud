import VerifiedTalmud.Catalog
/-! 14a:21–22. The first flag stands for the expected wording, “from the mountain”; the second for the word “covert” that the verse uses instead. Neither act is done at night: blood is not examined then, and capital cases are not judged then. David is not named in the cited words. -/
namespace Talmud.AbigailInTheCovert
open Catalog

def paragraph21 : List String := ["אביגיל", "דכתיב", "(שמואל", "א", "כה,", "כ)", "והיה", "היא", "רוכבת", "על", "החמור", "ויורדת", "בסתר", "ההר", "בסתר", "ההר", "מן", "ההר", "מיבעי", "ליה"]
def paragraph22 : List String := ["אמר", "רבה", "בר", "שמואל", "על", "עסקי", "דם", "הבא", "מן", "הסתרים", "נטלה", "דם", "והראתה", "לו", "אמר", "לה", "וכי", "מראין", "דם", "בלילה", "אמרה", "לו", "וכי", "דנין", "דיני", "נפשות", "בלילה", "אמר", "לה"]

def words : List String := paragraph21 ++ paragraph22
abbrev plainWording (saysFromTheMountain saysCovert : Bool) := saysFromTheMountain && !saysCovert
abbrev doneAtNight (bloodViewing capitalTrial : Bool) := !bloodViewing && !capitalTrial

def inPassage (p : Person) : Bool :=
  if p = «abigail» then decide ((words.drop 0).take 2 = ["אביגיל", "דכתיב"]) else
  if p = «rabbah-bar-shmuel» then decide ((words.drop 21).take 3 = ["רבה", "בר", "שמואל"]) else
  false

theorem textualCase (f : Bool) :
    (inPassage «abigail» = true ∧
     inPassage «rabbah-bar-shmuel» = true ∧
     (words.drop 14).take 6 = ["בסתר", "ההר", "מן", "ההר", "מיבעי", "ליה"]) ∧
    (plainWording f true = false) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

theorem consequence (b c : Bool) :
    (inPassage «abigail» = true ∧
     inPassage «rabbah-bar-shmuel» = true ∧
     (words.drop 36).take 11 = ["וכי", "מראין", "דם", "בלילה", "אמרה", "לו", "וכי", "דנין", "דיני", "נפשות", "בלילה"]) ∧
    (doneAtNight b c = true ↔ b = false ∧ c = false) := by
  refine ⟨by decide, ?_⟩
  cases b <;> cases c <;> decide

end Talmud.AbigailInTheCovert
