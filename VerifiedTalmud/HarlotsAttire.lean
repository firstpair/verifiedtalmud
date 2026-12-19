import VerifiedTalmud.Catalog
/-! 54a:1. Of a harlot. Wily of heart. -/
namespace Talmud.HarlotsAttire
open Catalog

def words : List String := ["שית", "זונה", "ונצורת", "לב:"]

abbrev verse3623 : Bool := true

theorem textualCase  :
    ((words.drop 0).take 2 = ["שית", "זונה"]) ∧
    (verse3623 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 2).take 2 = ["ונצורת", "לב:"]) ∧
    (verse3623 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.HarlotsAttire
