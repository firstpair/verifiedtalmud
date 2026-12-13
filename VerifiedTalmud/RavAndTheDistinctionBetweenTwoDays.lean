import VerifiedTalmud.Catalog
/-! 45a:1. Model the reported split under Yehuda. Take uniform permission as one possible common value under Shimon. Only the former produces a difference. For either possible common answer, matching the Sabbath result forces a mismatch on the festival, and conversely. This removes any dependence on assuming uniform permission. -/
namespace Talmud.RavAndTheDistinctionBetweenTwoDays
open Catalog

def words : List String := ["הכי", "נמי", "מיסתברא", "דרב", "כר'", "יהודה", "סבירא", "ליה", "דאמר", "רב", "מניחין", "נר", "על", "גבי", "דקל", "בשבת", "ואין", "מניחין", "נר", "ע\"ג", "דקל", "בי\"ט", "אי", "אמרת", "בשלמא", "דרב", "כרבי", "יהודה", "סבירא", "ליה", "היינו", "דשני", "בין", "שבת", "לי\"ט", "אלא", "אי", "אמרת", "כרבי", "שמעון", "סבירא", "ליה", "מה", "לי", "שבת", "ומה", "לי", "י\"ט"]

def permits (p : Person) (sabbath : Bool) := if p = «rabbi-yehudah-b-ilai» then sabbath else true

def inPassage (p : Person) : Bool :=
  if p = «rav» then decide ((words.drop 8).take 2 = ["דאמר", "רב"]) else
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 5).take 1 = ["יהודה"]) else
  if p = «shimon-bar-yochai» then decide ((words.drop 39).take 1 = ["שמעון"]) else
  false

theorem textualCase (p : Person) :
    (inPassage «rav» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «shimon-bar-yochai» = true ∧
     (words.drop 10).take 6 = ["מניחין", "נר", "על", "גבי", "דקל", "בשבת"] ∧
     (words.drop 16).take 6 = ["ואין", "מניחין", "נר", "ע\"ג", "דקל", "בי\"ט"] ∧
     (words.drop 30).take 2 = ["היינו", "דשני"]) ∧
    (p = «rabbi-yehudah-b-ilai» ∨ p = «shimon-bar-yochai» → (permits p true ≠ permits p false ↔ p = «rabbi-yehudah-b-ilai»)) := by
  refine ⟨by decide, ?_⟩
  rintro (rfl|rfl) <;> decide

theorem consequence (same : Bool) :
    (inPassage «rav» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «shimon-bar-yochai» = true ∧
     (words.drop 38).take 4 = ["כרבי", "שמעון", "סבירא", "ליה"] ∧
     (words.drop 42).take 6 = ["מה", "לי", "שבת", "ומה", "לי", "י\"ט"]) ∧
    ((same = permits «rabbi-yehudah-b-ilai» true ↔ same ≠ permits «rabbi-yehudah-b-ilai» false) ∧ ¬ (same = permits «rabbi-yehudah-b-ilai» true ∧ same = permits «rabbi-yehudah-b-ilai» false)) := by
  refine ⟨by decide, ?_⟩
  cases same <;> decide

end Talmud.RavAndTheDistinctionBetweenTwoDays
