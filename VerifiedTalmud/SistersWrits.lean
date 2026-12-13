import VerifiedTalmud.Catalog

namespace Talmud.SistersWrits
open Catalog

/- SOURCE: Yevamot 23b:1–3.
MODELING: Each man uncertain between the same two sisters gives two writs. Sum independent copies of the one- and two-man cases, keeping families disjoint. -/

def sistersWrits (single : Nat) (double : Nat) (writs : Nat) := writs=2*single+4*double

theorem criterion (single : Nat) (double : Nat) (writs : Nat) (h : sistersWrits single double writs) : writs=2*(single+2*double) := by
  unfold sistersWrits at *
  grind

theorem consequence (single : Nat) (double : Nat) (writs : Nat) (h : sistersWrits single double writs) : writs-2*(single+double)=2*double := by
  unfold sistersWrits at *
  grind

end Talmud.SistersWrits
