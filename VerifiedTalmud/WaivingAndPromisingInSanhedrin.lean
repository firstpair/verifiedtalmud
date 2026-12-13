import VerifiedTalmud.Catalog
/-! 24a:25. The first reading places Rava with Rabbi Yoḥanan. It leaves the promise to pay in dispute and puts waiver outside the dispute. The two readings therefore agree on promises. Extending disagreement to both cases changes the classification only for waiver. This is where the question of Rava’s alignment becomes pressing. -/
namespace Talmud.WaivingAndPromisingInSanhedrin
open Catalog

def words : List String := ["אי", "אמרת", "בשלמא", "באתן", "לך", "מחלוקת", "אבל", "במחול", "לך", "דברי", "הכל", "אין", "יכול", "לחזור", "בו", "רבא", "דאמר", "כרבי", "יוחנן", "אלא", "אי", "אמרת", "בין", "בזו", "ובין", "בזו", "מחלוקת", "רבא", "דאמר", "כמאן"]

def disputed (both promise : Bool) := both || promise

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 15).take 1 = ["רבא"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 18).take 1 = ["יוחנן"]) else
  false

theorem textualCase (b : Bool) :
    (inPassage «rava» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 3).take 12 = ["באתן", "לך", "מחלוקת", "אבל", "במחול", "לך", "דברי", "הכל", "אין", "יכול", "לחזור", "בו"] ∧
     (words.drop 15).take 4 = ["רבא", "דאמר", "כרבי", "יוחנן"]) ∧
    (disputed b true = true ∧ disputed b false = b) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

theorem consequence (p : Bool) :
    (inPassage «rava» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 22).take 8 = ["בין", "בזו", "ובין", "בזו", "מחלוקת", "רבא", "דאמר", "כמאן"]) ∧
    (disputed true p ≠ disputed false p ↔ p = false) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

end Talmud.WaivingAndPromisingInSanhedrin
