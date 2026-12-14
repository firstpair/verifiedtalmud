import VerifiedTalmud.Catalog
/-! 97b:9–10. He says the borrower pays the coin current at the time even if it grew like a sieve or a large measure. Rav Ashi deducts when produce became cheaper because of the coin. -/
namespace Talmud.CoinEnlarged
open Catalog

def paragraph9 : List String := ["בעא", "מיניה", "רבא", "מרב", "חסדא", "המלוה", "את", "חבירו", "על", "המטבע", "והוסיפו", "עליו", "מהו", "אמר", "לו", "נותן", "לו", "מטבע", "היוצא", "באותה", "שעה", "א\"ל", "ואפילו", "כי", "נפיא", "א\"ל", "אין", "א\"ל", "אפי'", "כי", "תרטיא", "א\"ל", "אין"]
def paragraph10 : List String := ["והא", "קא", "זיילין", "פירי", "אמר", "רב", "אשי", "חזינן", "אי", "מחמת", "טיבעא", "זיל", "מנכינן", "ליה"]

def words : List String := paragraph9 ++ paragraph10
abbrev paysFull (muchLarger cheapenedByCoin : Bool) := !cheapenedByCoin

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 2).take 1 = ["רבא"]) else
  if p = «rav-chisda» then decide ((words.drop 3).take 2 = ["מרב", "חסדא"]) else
  if p = «rav-ashi» then decide ((words.drop 38).take 2 = ["רב", "אשי"]) else
  false

theorem textualCase (m : Bool) :
    (inPassage «rava» = true ∧
     inPassage «rav-chisda» = true ∧
     inPassage «rav-ashi» = true ∧
     (words.drop 15).take 6 = ["נותן", "לו", "מטבע", "היוצא", "באותה", "שעה"]) ∧
    (paysFull m false = true) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

theorem consequence (m c : Bool) :
    (inPassage «rava» = true ∧
     inPassage «rav-chisda» = true ∧
     inPassage «rav-ashi» = true ∧
     (words.drop 41).take 6 = ["אי", "מחמת", "טיבעא", "זיל", "מנכינן", "ליה"]) ∧
    (paysFull m c = false ↔ c = true) := by
  refine ⟨by decide, ?_⟩
  cases m <;> cases c <;> decide

end Talmud.CoinEnlarged
