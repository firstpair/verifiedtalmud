import VerifiedTalmud.Catalog
/-! 38a:8. For herself? Entirely. -/
namespace Talmud.GirlNotAdultForHerself
open Catalog

def words : List String := ["אלא", "מעתה", "נערה", "ולא", "בוגרת", "ה\"נ", "דלעצמה", "בתולה", "ולא", "בעולה", "ה\"נ", "דלעצמה", "אלא", "לגמרי", "הכא", "נמי", "לגמרי"]

abbrev entirely4939 : Bool := true

theorem textualCase  :
    ((words.drop 2).take 5 = ["נערה", "ולא", "בוגרת", "ה\"נ", "דלעצמה"]) ∧
    (entirely4939 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 12).take 5 = ["אלא", "לגמרי", "הכא", "נמי", "לגמרי"]) ∧
    (entirely4939 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.GirlNotAdultForHerself
