import VerifiedTalmud.Catalog
/-! 9:5:3. Only the two explicit pairwise comparisons are modeled. The text does not supply a ranking across pairs here. -/
namespace Talmud.PairedSeverities
open Catalog

inductive Pair where | burningStoning | stranglingSword deriving DecidableEq
inductive Penalty where | burning | stoning | strangling | sword deriving DecidableEq
open Pair Penalty
def views (p : Person) (q : Pair) : Option (Penalty × Penalty) :=
  if p = «shimon-bar-yochai» then some (match q with
    | burningStoning => (burning,stoning)
    | stranglingSword => (strangling,sword))
  else none
theorem opposed (q : Pair) (a b : Penalty) (h : views «shimon-bar-yochai» q = some (a,b)) : a ≠ b := by
  cases q <;> simp [views] at h <;> obtain ⟨rfl,rfl⟩ := h <;> decide
theorem recover (q : Pair) :
    ((views «shimon-bar-yochai» q).map Prod.fst = some burning ↔ q = burningStoning) ∧
    ((views «shimon-bar-yochai» q).map Prod.snd = some sword ↔ q = stranglingSword) := by cases q <;> decide

end Talmud.PairedSeverities
