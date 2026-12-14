import VerifiedTalmud.Catalog
/-! 28b:23. Record the ruling as reported in the study hall. A true value means that such an eruv may be made. The story says he had no answer when asked in the villages. The model stores only the ruling quoted to him afterward. -/
namespace Talmud.MoistBeansReport
open Catalog

def words : List String := ["רבי", "ירמיה", "נפק", "לקירייתא", "בעו", "מיניה", "מהו", "לערב", "בפולין", "לחין", "לא", "הוה", "בידיה", "כי", "אתא", "לבי", "מדרשא", "אמרו", "ליה", "הכי", "אמר", "רבי", "ינאי", "מערבין", "בפולין", "לחין", "וכמה", "אמר", "רב", "יחיאל", "כמלא", "היד"]

abbrev ruling (p : Person) : Option Bool := if p = «rabbi-yannai» then some true else none

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yirmeyah» then decide ((words.drop 1).take 1 = ["ירמיה"]) else
  if p = «rabbi-yannai» then decide ((words.drop 22).take 1 = ["ינאי"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yirmeyah» = true ∧
     inPassage «rabbi-yannai» = true ∧
     (words.drop 19).take 7 = ["הכי", "אמר", "רבי", "ינאי", "מערבין", "בפולין", "לחין"]) ∧
    (ruling «rabbi-yannai» = some true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-yirmeyah» = true ∧
     inPassage «rabbi-yannai» = true ∧
     (words.drop 10).take 3 = ["לא", "הוה", "בידיה"]) ∧
    (ruling «rabbi-yirmeyah» = none ∧ ruling «rabbi-yirmeyah» ≠ ruling «rabbi-yannai») := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.MoistBeansReport
