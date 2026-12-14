import VerifiedTalmud.Catalog
/-! 62b:9. Read the verb from each side of the permission contrast. Only the initial letter changes. The mnemonic about bowing identifies the second form. Both verbs have four letters. -/
namespace Talmud.PappaMarduSpelling
open Catalog

def words : List String := ["אמר", "רב", "פפא", "מרדו", "זגיד", "ואכיל", "שרי", "סגיד", "ואכיל", "אסור", "וסימניך", "(שמות", "לד,", "יד)", "לא", "תשתחוה", "לאל", "אחר", "אמר", "שמואל", "שתיא", "חמרא", "אסירא", "וסימניך", "שתויי", "יין", "פסולין", "לעבודה", "ואמר", "שמואל", "מזגא", "חמרא", "אסירא"]

def letters (s : String) := s.toList.filter fun c => decide (1488 ≤ c.toNat ∧ c.toNat ≤ 1514)
def allowedWord := letters (words.getD 4 "")
def forbiddenWord := letters (words.getD 7 "")

def inPassage (p : Person) : Bool :=
  if p = «rav-pappa» then decide ((words.drop 2).take 1 = ["פפא"]) else
  if p = «shmuel-(amora)» then decide ((words.drop 19).take 1 = ["שמואל"]) else
  false

theorem textualCase  :
    (inPassage «rav-pappa» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     (words.drop 3).take 4 = ["מרדו", "זגיד", "ואכיל", "שרי"] ∧
     (words.drop 7).take 3 = ["סגיד", "ואכיל", "אסור"]) ∧
    (allowedWord.head? ≠ forbiddenWord.head? ∧ allowedWord.drop 1 = forbiddenWord.drop 1) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rav-pappa» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     (words.drop 10).take 8 = ["וסימניך", "(שמות", "לד,", "יד)", "לא", "תשתחוה", "לאל", "אחר"]) ∧
    (forbiddenWord.head? = some 'ס' ∧ allowedWord.length = 4 ∧ forbiddenWord.length = 4) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.PappaMarduSpelling
