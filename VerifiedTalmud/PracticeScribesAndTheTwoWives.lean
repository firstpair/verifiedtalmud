import VerifiedTalmud.Catalog
/-! 24b:4–6. The first flag says the document was written for the sake of divorce, the second that it was written for the woman divorced with it. Rav Pappa explains the first clause as scribes practising their writing, so the document was never written for divorce and is unfit whoever receives it; Rav Ashi supports this from the wording “scribes reading aloud”. The school of Rabbi Yishmael explains that even a bill written for divorce, for his own divorce of one wife, is unfit for the other wife: it must be written for the woman who receives it. -/
namespace Talmud.PracticeScribesAndTheTwoWives
open Catalog

def paragraph4 : List String := ["אמר", "רב", "פפא", "בסופרין", "העשויין", "להתלמד", "עסקינן", "אמר", "רב", "אשי", "דיקא", "נמי", "דקתני", "סופרין", "מקרין", "ולא", "קתני", "סופרין", "קוראין", "ש\"מ"]
def paragraph5 : List String := ["מאי", "יתר", "מיכן", "תנא", "דבי", "ר'", "ישמעאל", "לא", "זה", "שנכתב", "שלא", "לשום", "גירושין", "אלא", "אף", "זה", "שנכתב", "לשום", "גירושין", "פסול"]
def paragraph6 : List String := ["ולא", "זה", "שנכתב", "שלא", "לשום", "גירושין", "דידיה", "אלא", "אף", "זה", "שנכתב", "לשום", "גירושין", "דידיה", "פסול", "ולא", "זה", "שלא", "נכתב", "לשום", "גירושין", "הא", "אלא", "אף", "זה", "שנכתב", "לשום", "גירושין", "הא", "פסול"]

def words : List String := paragraph4 ++ paragraph5 ++ paragraph6
abbrev validForDivorce (forDivorce forThisWoman : Bool) : Bool := forDivorce && forThisWoman

def inPassage (p : Person) : Bool :=
  if p = «rav-pappa» then decide ((words.drop 0).take 4 = ["אמר", "רב", "פפא", "בסופרין"]) else
  if p = «rav-ashi» then decide ((words.drop 7).take 4 = ["אמר", "רב", "אשי", "דיקא"]) else
  false

theorem textualCase (w : Bool) :
    (inPassage «rav-pappa» = true ∧
     inPassage «rav-ashi» = true ∧
     (words.drop 3).take 4 = ["בסופרין", "העשויין", "להתלמד", "עסקינן"]) ∧
    (validForDivorce false w = false) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

theorem consequence  :
    (inPassage «rav-pappa» = true ∧
     inPassage «rav-ashi» = true ∧
     (words.drop 62).take 8 = ["אלא", "אף", "זה", "שנכתב", "לשום", "גירושין", "הא", "פסול"]) ∧
    (validForDivorce true false = false ∧ validForDivorce true true = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.PracticeScribesAndTheTwoWives
