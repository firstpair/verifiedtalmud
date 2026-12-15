import VerifiedTalmud.Catalog
/-! 40b:4. Compare only the sale and redemption routes in this argument about Sabbatical sanctity. True denotes a sale. Encode the two listed alternatives as exhaustive for this comparison. -/
namespace Talmud.JubileeSaleOrRedemption
open Catalog

def words : List String := ["מ\"ט", "דר'", "אלעזר", "דכתיב", "(ויקרא", "כה,", "יג)", "בשנת", "היובל", "הזאת", "וגו'", "וסמיך", "ליה", "וכי", "תמכרו", "ממכר", "דרך", "מקח", "ולא", "דרך", "חילול", "ורבי", "יוחנן", "מ\"ט", "דכתיב", "כי", "יובל", "היא", "קדש", "מה", "קדש", "בין", "דרך", "מקח", "בין", "דרך", "חילול", "אף", "שביעית", "בין", "דרך", "מקח", "בין", "דרך", "חילול"]

abbrev transfers (teacher : Person) (sale : Bool) := sale || decide (teacher = «rabbi-yochanan-b-napacha»)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-elazar-b-pedat» then decide ((words.drop 1).take 2 = ["דר'", "אלעזר"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 21).take 2 = ["ורבי", "יוחנן"]) else
  false

theorem textualCase (s : Bool) :
    (inPassage «rabbi-elazar-b-pedat» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 16).take 5 = ["דרך", "מקח", "ולא", "דרך", "חילול"] ∧
     (words.drop 21).take 3 = ["ורבי", "יוחנן", "מ\"ט"] ∧
     (words.drop 37).take 8 = ["אף", "שביעית", "בין", "דרך", "מקח", "בין", "דרך", "חילול"]) ∧
    (transfers «rabbi-elazar-b-pedat» s ≠ transfers «rabbi-yochanan-b-napacha» s ↔ s = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (s : Bool) :
    (inPassage «rabbi-elazar-b-pedat» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 29).take 8 = ["מה", "קדש", "בין", "דרך", "מקח", "בין", "דרך", "חילול"] ∧
     (words.drop 37).take 8 = ["אף", "שביעית", "בין", "דרך", "מקח", "בין", "דרך", "חילול"]) ∧
    (transfers «rabbi-yochanan-b-napacha» s = (s || !s)) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.JubileeSaleOrRedemption
