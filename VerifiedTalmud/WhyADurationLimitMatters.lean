import VerifiedTalmud.Catalog
/-! 113a:1. Use a finite cutoff for the minor and no cutoff for the proposed parallel. This models the argument about hesitation in marrying without predicting anyone’s conduct. The answer invokes the lack of a terminal point. Characterize exactly which proposed windows have a time beyond which refusal is never available. -/
namespace Talmud.WhyADurationLimitMatters
open Catalog

def words : List String := ["מימנעי", "ולא", "נסבי", "לה"]
def context112bp22 : List String := ["ומ\"ש", "קטנה", "דממאנה", "ומ\"ש", "חרשת", "דלא", "ממאנה", "דא\"כ"]


def exposed (deadline : Option Nat) (t : Nat) :=
  match deadline with
  | none => true
  | some n => decide (t < n)

theorem finiteWindow (n t : Nat) :
    ((context112bp22.drop 1).take 2 = ["קטנה", "דממאנה"] ∧
     (context112bp22.drop 4).take 3 = ["חרשת", "דלא", "ממאנה"] ∧
     (words.drop 0).take 1 = ["מימנעי"]) ∧
    (exposed (some n) t ≠ exposed none t ↔ n ≤ t) := by
  refine ⟨by decide, ?_⟩
  simp [exposed] <;> omega

theorem eventualClosure (d : Option Nat) :
    ((context112bp22.drop 1).take 2 = ["קטנה", "דממאנה"] ∧
     (context112bp22.drop 4).take 3 = ["חרשת", "דלא", "ממאנה"] ∧
     (words.drop 1).take 3 = ["ולא", "נסבי", "לה"]) ∧
    ((∃ n, ∀ t, n ≤ t → exposed d t = false) ↔ d ≠ none) := by
  refine ⟨by decide, ?_⟩
  cases d with
  | none =>
    simp [exposed]
    exact fun x => ⟨x, Nat.le_refl x⟩
  | some k =>
    refine ⟨fun _ => by simp, fun _ => ⟨k, ?_⟩⟩
    intro t ht
    simp [exposed, Nat.not_lt.mpr ht]

end Talmud.WhyADurationLimitMatters
