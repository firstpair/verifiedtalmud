import VerifiedTalmud.Catalog
/-! 47b:15. When people came before Rabbi Ḥiyya about a youth who had not developed signs, he told them to fatten him if he was thin and to make him thin if he was fat. The signs sometimes come because of thinness and sometimes because of fatness, so either change may bring them. The flags mark thinness and fatness. -/
namespace Talmud.RabbiHiyyaFattensOrThinsTheYouth
open Catalog

def words : List String := ["כי", "אתו", "לקמיה", "דרבי", "חייא", "אי", "כחיש", "אמר", "להו", "אבריוה", "אי", "בריא", "אמר", "להו", "אכחשוה", "דהני", "סימנים", "זימנין", "דאתו", "מחמת", "כחישותא", "זימנין", "דאתו", "מחמת", "בריאותא"]

abbrev advice (p : Person) (thin : Bool) : String := if p = «rabbi-chiyya» then (if thin then "fatten" else "thin") else "none"
abbrev signsFrom (thin fat : Bool) : Bool := thin || fat

def inPassage (p : Person) : Bool :=
  if p = «rabbi-chiyya» then decide ((words.drop 3).take 2 = ["דרבי", "חייא"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-chiyya» = true ∧
     (words.drop 5).take 5 = ["אי", "כחיש", "אמר", "להו", "אבריוה"]) ∧
    (advice «rabbi-chiyya» true = "fatten" ∧ advice «rabbi-chiyya» false = "thin") := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-chiyya» = true ∧
     (words.drop 17).take 8 = ["זימנין", "דאתו", "מחמת", "כחישותא", "זימנין", "דאתו", "מחמת", "בריאותא"]) ∧
    (signsFrom true false = true ∧ signsFrom false true = true ∧ signsFrom false false = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.RabbiHiyyaFattensOrThinsTheYouth
