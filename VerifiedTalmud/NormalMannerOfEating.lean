import VerifiedTalmud.Catalog
/-! 24b:5. The flags record eating a forbidden food and eating it in the normal manner. Raw fat is eaten, but not in the normal manner. -/
namespace Talmud.NormalMannerOfEating
open Catalog

def words : List String := ["א\"ר", "אבהו", "א\"ר", "יוחנן", "כל", "איסורין", "שבתורה", "אין", "לוקין", "עליהן", "אלא", "דרך", "אכילתן", "למעוטי", "מאי", "אמר", "רב", "שימי", "בר", "אשי", "למעוטי", "שאם", "אכל", "חלב", "חי", "שפטור"]

abbrev lashes (ate normalWay : Bool) := ate && normalWay

def inPassage (p : Person) : Bool :=
  if p = «rabbi-abahu» then decide ((words.drop 1).take 1 = ["אבהו"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 3).take 1 = ["יוחנן"]) else
  if p = «rav-shimi-b-ashi» then decide ((words.drop 17).take 3 = ["שימי", "בר", "אשי"]) else
  false

theorem textualCase (a n : Bool) :
    (inPassage «rabbi-abahu» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rav-shimi-b-ashi» = true ∧
     (words.drop 4).take 9 = ["כל", "איסורין", "שבתורה", "אין", "לוקין", "עליהן", "אלא", "דרך", "אכילתן"]) ∧
    (lashes a n = true ↔ a = true ∧ n = true) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases n <;> decide

theorem consequence  :
    (inPassage «rabbi-abahu» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rav-shimi-b-ashi» = true ∧
     (words.drop 21).take 5 = ["שאם", "אכל", "חלב", "חי", "שפטור"]) ∧
    (lashes true false = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.NormalMannerOfEating
