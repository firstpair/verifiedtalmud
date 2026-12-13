import VerifiedTalmud.Catalog

namespace Talmud.AbsentAllowance
open Catalog

/- SOURCE: Ketubot 65a:5.
MODELING: Abaye explains the absent-husband wine allowance for the one and two cup practices only. -/

def absentAllowance (p : Person) (usual : Nat) (absent : Nat) := p=abaye ∧ ((usual=2 ∧ absent=1) ∨ (usual=1 ∧ absent=0))

theorem criterion (usual : Nat) (absent : Nat) (h : absentAllowance abaye usual absent) : usual=absent+1 := by
  unfold absentAllowance at *
  grind

theorem consequence (usual : Nat) (absent : Nat) (h : absentAllowance abaye usual absent) (n : Nat) (k : absentAllowance abaye n absent) : n=usual := by
  unfold absentAllowance at *
  grind

end Talmud.AbsentAllowance
