import VerifiedTalmud.Catalog

namespace Talmud.DateEstimation
open Catalog

/- SOURCE: Jerusalem Talmud Demai 2:1:4.
MODELING: Alexander cannot estimate a majority for Nicolaus dates. Model uncertainty by a possible interval of Jewish supply, with strict majority and ties left open. -/

def undetermined (p : Person) (lower : Nat) (upper : Nat) (total : Nat) := p=«rebbi-alexander-from-edoqa» ∧ ¬(total<2*lower) ∧ ¬(2*upper<total)

theorem weakBounds (lower : Nat) (upper : Nat) (total : Nat) : undetermined «rebbi-alexander-from-edoqa» lower upper total ↔ 2*lower≤total ∧ total≤2*upper := by
  unfold undetermined at *
  grind

theorem oddSupply (lower : Nat) (upper : Nat) (total : Nat) : undetermined «rebbi-alexander-from-edoqa» lower upper (2*total+1) → lower<upper := by
  unfold undetermined at *
  grind

end Talmud.DateEstimation
