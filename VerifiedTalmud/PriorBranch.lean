import VerifiedTalmud.Catalog

/-!
SOURCE: Bava Batra 116b:2-3. The Gemara transfers Isaac’s priority in Esau’s estate to Isaac’s descendant Jacob before Abraham.
MODEL: Order the two branches by proximity of the intervening father, and prefer the living father within his own branch. Limit candidates to this comparison.
-/
namespace Talmud.PriorBranch
open Catalog

def rank (alive : Bool) (v : Person) := if v=«isaac» then (if alive then 0 else 3) else if v=«jacob» then 1 else 2

theorem priority (a : Bool) :
    rank a «jacob»<rank a «abraham» ∧ (rank a «isaac»<rank a «jacob» ↔ a=true) := by
  cases a <;> decide

theorem unique (x : Person) :
    rank false x<rank false «abraham» ↔ x=«jacob» := by
  simp [rank,«isaac»,«jacob»,«abraham»] at * <;> grind

end Talmud.PriorBranch
