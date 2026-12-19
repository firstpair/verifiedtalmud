import VerifiedTalmud.Catalog
/-! 29a:1. Still disqualified. I am disqualified for you. -/
namespace Talmud.RelativesWhoBecameDistant
open Catalog

def words : List String := ["קרובים", "ונתרחקו", "הוו", "אתו", "לקמיה", "לדינא", "אמר", "להו", "פסילנא", "לכו", "לדינא"]

abbrev disqualified3617 : Bool := true

theorem textualCase  :
    ((words.drop 0).take 2 = ["קרובים", "ונתרחקו"]) ∧
    (disqualified3617 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 8).take 3 = ["פסילנא", "לכו", "לדינא"]) ∧
    (disqualified3617 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.RelativesWhoBecameDistant
