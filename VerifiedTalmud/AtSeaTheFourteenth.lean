import VerifiedTalmud.Catalog
/-! 21a:10. The fifteenth. The fourteenth. -/
namespace Talmud.AtSeaTheFourteenth
open Catalog

def words : List String := ["אימת", "משלים", "בחמיסר", "והא", "אנן", "מארביסר", "מבערינן", "לדידהו", "דמגלו", "להו", "עלמא", "מארביסר", "משלים:"]

abbrev completes3447 (atSea : Bool) : Nat := if atSea then 14 else 15

theorem textualCase  :
    ((words.drop 0).take 3 = ["אימת", "משלים", "בחמיסר"]) ∧
    (completes3447 false = 15) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 7).take 6 = ["לדידהו", "דמגלו", "להו", "עלמא", "מארביסר", "משלים:"]) ∧
    (completes3447 true = 14) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.AtSeaTheFourteenth
