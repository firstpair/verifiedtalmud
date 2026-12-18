import VerifiedTalmud.Catalog
/-! 101a:1. The flag says whether he used dregs left from earlier dyeing. Dye from the cauldron’s dregs gives an inferior garment. -/
namespace Talmud.DregsOfTheCauldron
open Catalog

def words : List String := ["כפרא", "דודי:"]

abbrev inferior2435 (dregs : Bool) : Bool := dregs

theorem textualCase  :
    ((words.drop 0).take 1 = ["כפרא"]) ∧
    (inferior2435 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 1).take 1 = ["דודי:"]) ∧
    (inferior2435 true = true ∧ inferior2435 false = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.DregsOfTheCauldron
