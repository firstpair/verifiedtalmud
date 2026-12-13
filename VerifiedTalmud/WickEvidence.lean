import VerifiedTalmud.Catalog

namespace Talmud.WickEvidence
open Catalog
set_option autoImplicit false

def residue (p : Person) (u d n : Nat) := p=«rabbi-shmuel-b-yitzhak» ∧ (u+d=n ∧ 0<n)

theorem comparison (u d v r n : Nat) (x : residue «rabbi-shmuel-b-yitzhak» u d n) (y : residue «rabbi-shmuel-b-yitzhak» v r n) : (u<v ↔ r<d) ∧ (u=v ↔ d=r) := by
  unfold residue at *
  grind

theorem ambiguity (n : Nat) (h : 1<n) : residue «rabbi-shmuel-b-yitzhak» n 0 n ∧ residue «rabbi-shmuel-b-yitzhak» (n-1) 1 n := by
  unfold residue at *
  grind

end Talmud.WickEvidence
