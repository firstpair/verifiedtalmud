import VerifiedTalmud.Catalog

namespace Talmud.DualWrits
open Catalog

/- SOURCE: Jerusalem Talmud Yevamot 5:5:1.
MODELING: After maamar with one woman compare another maamar with the other versus a writ to the other. Count independent cases of the two patterns only. -/

def dualWrits (double : Nat) (mixed : Nat) (writs : Nat) (releases : Nat) := writs=2*double+mixed ∧ releases=double+mixed

theorem criterion (double : Nat) (mixed : Nat) (writs : Nat) (releases : Nat) (h : dualWrits double mixed writs releases) : writs-releases=double := by
  unfold dualWrits at *
  grind

theorem consequence (double : Nat) (mixed : Nat) (writs : Nat) (releases : Nat) (h : dualWrits double mixed writs releases) : 2*releases-writs=mixed := by
  unfold dualWrits at *
  grind

end Talmud.DualWrits
