import VerifiedTalmud.Catalog
/-! 114b:3. On the initial reading the collectors are robbers. The proposed proof needs despair in both cases. The abbreviated continuation includes bandits, initially classified as thieves. This is the premise challenged below. -/
namespace Talmud.CollectorsDonkeyAsEvidence
open Catalog

def words : List String := ["ת\"ש", "נטלו", "מוכסין", "חמורו", "וכו'"]

abbrev covers503 (robber thief : Bool) := robber && thief

theorem textualCase  :
    ((words.drop 0).take 4 = ["ת\"ש", "נטלו", "מוכסין", "חמורו"]) ∧
    (covers503 false true = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 3).take 2 = ["חמורו", "וכו'"]) ∧
    (covers503 true false = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.CollectorsDonkeyAsEvidence
