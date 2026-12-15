import VerifiedTalmud.Catalog
/-! 17a:1. The shared prohibition is the stated object of the juxtaposition. Excluding a derivation of quantities leaves the numerical thresholds themselves unspecified. -/
namespace Talmud.WhereTheJuxtapositionStops
open Catalog

def words : List String := ["אמר", "ליה", "כי", "קא", "מקיש", "רחמנא", "(ויקרא", "כ", "כה)", "לבל", "תשקצו", "אבל", "לשיעורין", "לא"]

inductive Issue where | prohibition | quantities deriving DecidableEq
abbrev transfers (issue : Issue) := issue = .prohibition

theorem textualCase  :
    ((words.drop 2).take 4 = ["כי", "קא", "מקיש", "רחמנא"] ∧
     (words.drop 9).take 2 = ["לבל", "תשקצו"]) ∧
    (transfers .prohibition) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (i : Issue) :
    ((words.drop 11).take 3 = ["אבל", "לשיעורין", "לא"]) ∧
    (¬ transfers i ↔ i = .quantities) := by
  refine ⟨by decide, ?_⟩
  cases i <;> decide

end Talmud.WhereTheJuxtapositionStops
