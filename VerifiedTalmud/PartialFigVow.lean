import VerifiedTalmud.Catalog
/-! 87b:1–2. THREE POSITIONS The husband names only the figs in a single vow covering figs and grapes. Track the extent of his act. -/
namespace Talmud.PartialFigVow
open Catalog

inductive Extent where | neither | figs | both deriving DecidableEq
def effect (p : Option Person) (uphold : Bool) : Extent :=
  if p = none then .figs else if uphold ∨ p = some «rabbi-akiva» then .both else .neither

theorem annulment :
    [effect (some «rabbi-yishmael-b-elisha») false,effect (some «rabbi-akiva») false,effect none false].Nodup := by decide

theorem alignment (u : Bool) :
    effect (some «rabbi-yishmael-b-elisha») u = effect (some «rabbi-akiva») u ↔ u = true := by cases u <;> decide

theorem limited (u : Bool) :
    effect none u ≠ effect (some «rabbi-yishmael-b-elisha») u ∧ effect none u ≠ effect (some «rabbi-akiva») u := by
  cases u <;> decide

end Talmud.PartialFigVow
