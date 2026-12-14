import VerifiedTalmud.Catalog
/-! 47a:17. A true flag means a ruling was issued in accordance with a named sage. The inference is that someone disagreed with him. Rabbi Asi reports the ruling in Rabbi Yoḥanan’s name. The questioner’s name is bracketed in the source and is not encoded. -/
namespace Talmud.RulingImpliesDissent
open Catalog

def words : List String := ["ואמרינן", "רבי", "(אליעזר)", "לא", "על", "לבי", "מדרשא", "אשכחיה", "לרבי", "אסי", "דהוה", "קאים", "אמר", "ליה", "מאי", "אמור", "בבי", "מדרשא", "אמר", "ליה", "הכי", "אמר", "רבי", "יוחנן", "הלכה", "כרבי", "יוסי", "מכלל", "דיחידאה", "פליג", "עליה"]

abbrev disputed (ruledLike : Bool) := ruledLike

def inPassage (p : Person) : Bool :=
  if p = «rabbi-assi» then decide ((words.drop 8).take 2 = ["לרבי", "אסי"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 23).take 1 = ["יוחנן"]) else
  if p = «rabbi-yose-b-chalafta» then decide ((words.drop 25).take 2 = ["כרבי", "יוסי"]) else
  false

theorem textualCase (r : Bool) :
    (inPassage «rabbi-assi» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-yose-b-chalafta» = true ∧
     (words.drop 24).take 7 = ["הלכה", "כרבי", "יוסי", "מכלל", "דיחידאה", "פליג", "עליה"]) ∧
    (disputed r = true ↔ r = true) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

theorem consequence (a b : Bool) :
    (inPassage «rabbi-assi» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-yose-b-chalafta» = true ∧
     (words.drop 14).take 4 = ["מאי", "אמור", "בבי", "מדרשא"]) ∧
    (disputed a = disputed b ↔ a = b) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

end Talmud.RulingImpliesDissent
