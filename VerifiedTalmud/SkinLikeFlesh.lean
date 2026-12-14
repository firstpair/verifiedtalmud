import VerifiedTalmud.Catalog
/-! 76b:18. The flag marks the reading “skin or flesh”, on which each counts on its own; the other reading, “skin and flesh”, adds them. Ulla’s statement treats skin like flesh, so skin alone counts. Rav Naḥman reads “skin and flesh”, which would add the two; Ulla’s text reads “skin or flesh”, where each counts alone. -/
namespace Talmud.SkinLikeFlesh
open Catalog

def words : List String := ["אמר", "עולא", "אמר", "רבי", "יוחנן", "עור", "הרי", "הוא", "כבשר", "א\"ל", "רב", "נחמן", "לעולא", "ולימא", "מר", "עור", "מצטרף", "לבשר", "דהא", "עור", "ובשר", "קתני", "א\"ל", "אנן", "עור", "או", "בשר", "תנינן"]

abbrev measure (skinOrFlesh : Bool) (skin flesh : Nat) : Nat := if skinOrFlesh then max skin flesh else skin + flesh

def inPassage (p : Person) : Bool :=
  if p = «ulla» then decide ((words.drop 0).take 3 = ["אמר", "עולא", "אמר"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 2).take 4 = ["אמר", "רבי", "יוחנן", "עור"]) else
  if p = «rav-nachman-b-yaakov» then decide ((words.drop 9).take 4 = ["א\"ל", "רב", "נחמן", "לעולא"]) else
  false

theorem textualCase  :
    (inPassage «ulla» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rav-nachman-b-yaakov» = true ∧
     (words.drop 5).take 4 = ["עור", "הרי", "הוא", "כבשר"]) ∧
    (measure true 3 0 = 3 ∧ measure true 0 3 = 3) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «ulla» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rav-nachman-b-yaakov» = true ∧
     (words.drop 23).take 5 = ["אנן", "עור", "או", "בשר", "תנינן"]) ∧
    (measure false 1 1 = 2 ∧ measure true 1 1 = 1) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.SkinLikeFlesh
