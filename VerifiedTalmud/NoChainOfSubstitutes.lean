import VerifiedTalmud.Catalog
/-! 13a:4. Use generation zero for an eligible original and count only substitutions. No positive generation can transmit status this way. Follow a single branch, keeping its current depth on a failed attempt. One attempt reaches a fixed point whatever the starting depth. This says nothing about parallel substitutions from the original. -/
namespace Talmud.NoChainOfSubstitutes
open Catalog

def words : List String := ["ואין", "תמורה", "עושה", "תמורה", "כו'", "מאי", "טעמא", "אמר", "קרא", "(ויקרא", "כז,", "י)", "ותמורתו", "ולא", "תמורת", "תמורתו"]


def canProduce (generation : Nat) := decide (generation = 0)
def nextDepth (d : Nat) := if canProduce d then d+1 else d

theorem firstGeneration (k : Nat) :
    ((words.drop 12).take 4 = ["ותמורתו", "ולא", "תמורת", "תמורתו"]) ∧
    (canProduce k = false ↔ 1 ≤ k) := by
  refine ⟨by decide, ?_⟩
  simp [canProduce] <;> omega

theorem noSecondStep (n : Nat) :
    ((words.drop 0).take 4 = ["ואין", "תמורה", "עושה", "תמורה"]) ∧
    (nextDepth (nextDepth n) = nextDepth n) := by
  refine ⟨by decide, ?_⟩
  cases n <;> simp [nextDepth, canProduce]

end Talmud.NoChainOfSubstitutes
