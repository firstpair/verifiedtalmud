import VerifiedTalmud.Catalog
/-! 24b:20. The mishna opens here and supplies the formulas on 25a:1. The opening blessing by the good is classified separately. Track the three later examples governed by the final verb. In the continuation distinguish the opening classification from the three cases placed under the closing instruction. This identifies the wording only. -/
namespace Talmud.TheOpeningOfThePrayerFormulas
open Catalog

def words : List String := ["מתני׳", "האומר"]

inductive Formula where | goodAlone | nest | goodOnly | repeatedThanks deriving DecidableEq
abbrev silenced1680 (f : Formula) := decide (f ≠ .goodAlone)

theorem textualCase  :
    ((words.drop 0).take 2 = ["מתני׳", "האומר"]) ∧
    ([Formula.goodAlone,.nest,.goodOnly,.repeatedThanks].filter silenced1680 = [.nest,.goodOnly,.repeatedThanks]) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (f : Formula) :
    ((words.drop 1).take 1 = ["האומר"]) ∧
    (silenced1680 f = false ↔ f = .goodAlone) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

end Talmud.TheOpeningOfThePrayerFormulas
