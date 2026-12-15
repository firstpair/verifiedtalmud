import VerifiedTalmud.Catalog
/-! 56b:3. Numbers: 1 wearing, 2 sowing, 3 crossbreeding animals, 4 grafting trees. Rabbi Elazar of the baraita is left unnamed, since the Tanna is not identified. Only crossbreeding animals and grafting trees. -/
namespace Talmud.NoahidesAndDiverseKinds
open Catalog

def words : List String := ["רבי", "אלעזר", "אומר", "אף", "על", "הכלאים", "מותרין", "בני", "נח", "ללבוש", "כלאים", "ולזרוע", "כלאים", "ואין", "אסורין", "אלא", "בהרבעת", "בהמה", "ובהרכבת", "האילן"]

abbrev forbidden (kind : Nat) : Bool := kind = 3 || kind = 4

theorem textualCase  :
    ((words.drop 6).take 7 = ["מותרין", "בני", "נח", "ללבוש", "כלאים", "ולזרוע", "כלאים"]) ∧
    (forbidden 1 = false ∧ forbidden 2 = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 13).take 7 = ["ואין", "אסורין", "אלא", "בהרבעת", "בהמה", "ובהרכבת", "האילן"]) ∧
    (forbidden 3 = true ∧ forbidden 4 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.NoahidesAndDiverseKinds
