import VerifiedTalmud.Catalog
/-! 131b:7. Others derive. Four species. -/
namespace Talmud.LulavFourSpecies
open Catalog

def words : List String := ["וליכתוב", "רחמנא", "בלולב", "וניתו", "הנך", "ונילפו", "מיניה", "משום", "דאיכא", "למיפרך", "מה", "ללולב", "שכן", "טעון", "ארבעה", "מינים:"]

abbrev refute4133 : Bool := true

theorem textualCase  :
    ((words.drop 0).take 3 = ["וליכתוב", "רחמנא", "בלולב"]) ∧
    (refute4133 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 10).take 6 = ["מה", "ללולב", "שכן", "טעון", "ארבעה", "מינים:"]) ∧
    (refute4133 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.LulavFourSpecies
