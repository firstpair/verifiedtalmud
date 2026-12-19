import VerifiedTalmud.Catalog
/-! 31a:1. Yes. Another’s silk. -/
namespace Talmud.TearingSilk
open Catalog

def words : List String := ["וקרע", "שיראין", "של", "חבירו"]

abbrev tore4343 : Bool := true

theorem textualCase  :
    ((words.drop 0).take 1 = ["וקרע"]) ∧
    (tore4343 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 1).take 3 = ["שיראין", "של", "חבירו"]) ∧
    (tore4343 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TearingSilk
