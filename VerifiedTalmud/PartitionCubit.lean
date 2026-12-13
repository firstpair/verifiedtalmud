import VerifiedTalmud.Catalog

namespace Talmud.PartitionCubit
open Catalog

/- SOURCE: Yoma 52a:3–5.
MODELING: Test the numerical argument about Solomon’s one-cubit partition. Let inner and outer contributions denote portions counted in the stated twenty and forty. Consider also the alternative of both measurements excluding walls. -/

def measured (owner : Person) (inner outer wallIn wallOut : Nat) :=
 owner=«king-solomon» ∧ inner+wallIn=20 ∧ outer+wallOut=40 ∧ wallIn+wallOut≤1

theorem net (i o a b : Nat) (h : measured «king-solomon» i o a b) : i+o=59 ↔ a+b=1 := by
  unfold measured at *
  grind

theorem models : measured «king-solomon» 19 40 1 0 ∧ measured «king-solomon» 20 39 0 1 ∧ measured «king-solomon» 20 40 0 0 := by
  unfold measured at *
  grind

end Talmud.PartitionCubit
