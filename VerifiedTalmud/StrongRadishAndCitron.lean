import VerifiedTalmud.Catalog
/-! 108b:5. Read strong as strong salt water, followed by salting a radish and the teaching beginning with a citron. The numbers give the paragraphs on this page. The radish occurs again alongside the citron in paragraph 8. Use the first corresponding topic for each cue. -/
namespace Talmud.StrongRadishAndCitron
open Catalog

def words : List String := ["(עזין", "צנון", "ואתרוג", "סימן):"]

inductive Cue where | strong | radish | citron deriving DecidableEq
abbrev first1727 : Cue → Nat | .strong => 6 | .radish => 7 | .citron => 8

theorem textualCase  :
    ((words.drop 0).take 4 = ["(עזין", "צנון", "ואתרוג", "סימן):"]) ∧
    (first1727 .strong + 1 = first1727 .radish ∧ first1727 .radish + 1 = first1727 .citron) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (a b : Cue) :
    ((words.drop 0).take 4 = ["(עזין", "צנון", "ואתרוג", "סימן):"]) ∧
    (first1727 a = first1727 b ↔ a = b) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

end Talmud.StrongRadishAndCitron
