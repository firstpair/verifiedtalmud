import VerifiedTalmud.Catalog
/-! 31a:16. The numbers are the chapters of Ezekiel given in the printed citations for the dry bones and for Gog. The number is the chapter of Exodus in the printed citation. -/
namespace Talmud.IntermediateSabbathReadings
open Catalog

def words : List String := ["אמר", "רב", "הונא", "אמר", "רב", "שבת", "שחל", "להיות", "בחולו", "של", "מועד", "בין", "בפסח", "בין", "בסוכות", "מקרא", "קרינן", "(שמות", "לג,", "יב)", "ראה", "אתה", "אפטורי", "בפסח", "(יחזקאל", "לז,", "ד)", "העצמות", "היבשות", "ובסוכות", "(יחזקאל", "לח,", "יח)", "ביום", "בא", "גוג"]

abbrev haftarah (pesach : Bool) : Nat := if pesach then 37 else 38
abbrev torah (_pesach : Bool) : Nat := 33

def inPassage (p : Person) : Bool :=
  if p = «rav-huna» then decide ((words.drop 2).take 1 = ["הונא"]) else
  if p = «rav» then decide ((words.drop 3).take 3 = ["אמר", "רב", "שבת"]) else
  false

theorem textualCase (a b : Bool) :
    (inPassage «rav-huna» = true ∧
     inPassage «rav» = true ∧
     (words.drop 27).take 2 = ["העצמות", "היבשות"] ∧
     (words.drop 33).take 3 = ["ביום", "בא", "גוג"]) ∧
    (haftarah a = haftarah b ↔ a = b) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

theorem consequence (a b : Bool) :
    (inPassage «rav-huna» = true ∧
     inPassage «rav» = true ∧
     (words.drop 11).take 6 = ["בין", "בפסח", "בין", "בסוכות", "מקרא", "קרינן"]) ∧
    (torah a = torah b) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

end Talmud.IntermediateSabbathReadings
