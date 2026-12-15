import VerifiedTalmud.Catalog
/-! 9b:1. Assume the third observer is unrelated and each flag indicates availability for selection. The mere sight of the event need not enroll everyone. Compare existence of a pair before and after making the second brother available. -/
namespace Talmud.TwoBrothersAndAnIndependentObserver
open Catalog

def words : List String := ["מה", "יעשו", "שני", "אחים", "ואחד", "שראו", "באחד", "שהרג", "את", "הנפש"]

abbrev possiblePair (a b third : Bool) := third && (a || b)

theorem textualCase (a b t : Bool) :
    ((words.drop 0).take 10 = ["מה", "יעשו", "שני", "אחים", "ואחד", "שראו", "באחד", "שהרג", "את", "הנפש"]) ∧
    (possiblePair a b t = true ↔ t = true ∧ (a = true ∨ b = true)) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> cases t <;> decide

theorem consequence (a t : Bool) :
    ((words.drop 2).take 8 = ["שני", "אחים", "ואחד", "שראו", "באחד", "שהרג", "את", "הנפש"]) ∧
    (possiblePair a true t ≠ possiblePair a false t ↔ a = false ∧ t = true) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases t <;> decide

end Talmud.TwoBrothersAndAnIndependentObserver
