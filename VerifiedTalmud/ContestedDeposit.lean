import VerifiedTalmud.Catalog

namespace Talmud.ContestedDeposit
open Catalog

/- SOURCE: Jerusalem Talmud Bava Metzia 3:3:1.
MODELING: Generalize the two competing deposits to ordered integral amounts, with both parties claiming the larger. Compare immediate distributions, not ownership of the residue. Exclude voluntary confession, a distinct opening case. -/

def holdsAll (p : Person) (low high escrow : Nat) :=
  p = «rabbi-yose-b-chalafta» ∧ low ≤ high ∧ escrow = low+high

def baseline (low high : Nat) := high-low

theorem conservation (a b : Nat) (order : a ≤ b) :
    2*a + baseline a b = a+b := by
  unfold baseline
  omega

theorem increment (a b e : Nat) (h : holdsAll «rabbi-yose-b-chalafta» a b e) :
    e - baseline a b = 2*a ∧ (e = baseline a b ↔ a=0) := by
  unfold holdsAll at h
  unfold baseline
  omega

theorem honestMinimum (a b x : Nat) (h : a ≤ b) (cap : x ≤ a) :
    baseline a b ≤ a+b-2*x ∧ (baseline a b = a+b-2*x ↔ x=a) := by
  unfold baseline
  omega

theorem vessels (e : Nat) (h : holdsAll «rabbi-yose-b-chalafta» 100 1000 e) :
    e = 1100 ∧ baseline 100 1000 = 900 := by
  unfold holdsAll at h
  unfold baseline
  omega

end Talmud.ContestedDeposit
