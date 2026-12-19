import VerifiedTalmud.Catalog
/-! 101b:1. Of. Donkeys. -/
namespace Talmud.BurialOfDonkeys
open Catalog

def words : List String := ["קבורת", "חמורים", "היא", "זו"]

abbrev donkey5402 : Bool := true

theorem textualCase  :
    ((words.drop 0).take 1 = ["קבורת"]) ∧
    (donkey5402 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 1).take 3 = ["חמורים", "היא", "זו"]) ∧
    (donkey5402 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.BurialOfDonkeys
