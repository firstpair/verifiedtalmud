import VerifiedTalmud.Catalog
/-! 68a:22. A true flag means the thief sold after the owner despaired. Rav Sheshet requires that the sale take effect, as slaughter does. -/
namespace Talmud.SaleBeforeDespair
open Catalog

def words : List String := ["רב", "נחמן", "אמר", "חייב", "ומכרו", "אמר", "רחמנא", "והא", "זבין", "לא", "שנא", "לפני", "יאוש", "לא", "שנא", "לאחר", "יאוש", "רב", "ששת", "אמר", "פטור", "חיוביה", "לאחר", "יאוש", "הוא", "דאהנו", "מעשיו", "אבל", "לפני", "יאוש", "דלא", "אהנו", "מעשיו", "לא", "מיחייב", "דומיא", "דטביחה", "בעינן", "דאהנו", "מעשיו"]

abbrev nahmanLiable (_afterDespair : Bool) := true
abbrev sheshetLiable (afterDespair : Bool) := afterDespair

def inPassage (p : Person) : Bool :=
  if p = «rav-nachman-b-yaakov» then decide ((words.drop 0).take 2 = ["רב", "נחמן"]) else
  if p = «rav-sheshet» then decide ((words.drop 17).take 2 = ["רב", "ששת"]) else
  false

theorem textualCase (d : Bool) :
    (inPassage «rav-nachman-b-yaakov» = true ∧
     inPassage «rav-sheshet» = true ∧
     (words.drop 9).take 8 = ["לא", "שנא", "לפני", "יאוש", "לא", "שנא", "לאחר", "יאוש"]) ∧
    (nahmanLiable d = true) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

theorem consequence (d : Bool) :
    (inPassage «rav-nachman-b-yaakov» = true ∧
     inPassage «rav-sheshet» = true ∧
     (words.drop 21).take 6 = ["חיוביה", "לאחר", "יאוש", "הוא", "דאהנו", "מעשיו"] ∧
     (words.drop 27).take 8 = ["אבל", "לפני", "יאוש", "דלא", "אהנו", "מעשיו", "לא", "מיחייב"]) ∧
    (nahmanLiable d ≠ sheshetLiable d ↔ d = false) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

end Talmud.SaleBeforeDespair
