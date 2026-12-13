import VerifiedTalmud.Catalog
/-! 51b:9–11. DILEMMA A numerical coincidence does not settle the two questions left open. -/
namespace Talmud.PitEquivalence
open Catalog

def score (p : Person) (depth wet : Nat) := if p = «rabbah-bar-bar-chanah» then depth - wet + 2*wet else 0

theorem same (d w : Nat) (h : w ≤ d) :
    score «rabbah-bar-bar-chanah» d w = score «rabbah-bar-bar-chanah» 8 2 ↔ d+w = 10 := by
  simp [score]; omega

theorem unresolved : score «rabbah-bar-bar-chanah» 9 1 = score «rabbah-bar-bar-chanah» 7 3 ∧
    score «rabbah-bar-bar-chanah» 9 1 = score «rabbah-bar-bar-chanah» 8 2 := by decide

end Talmud.PitEquivalence
