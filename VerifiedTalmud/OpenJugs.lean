import VerifiedTalmud.Catalog

namespace Talmud.OpenJugs
open Catalog

/- SOURCE: Jerusalem Talmud Avodah Zarah 5:4:2.
MODELING: Model only the proposed opening-based explanation for Abbahu’s decision. The continuation explicitly includes less-than-full containers. Count positive quantities up to the vessel’s capacity. No inference about other transport rules. -/

def covered (judge : Person) (openJug : Prop) (capacity amount : Nat) :=
  judge=«rabbi-abahu» ∧ openJug ∧ ((amount=capacity ∧ 0<amount) ∨ (0<amount ∧ amount<capacity))

theorem uniform (o : Prop) (n : Nat) (h : 0<n) :
    (∀ q, 0<q → q≤n → covered «rabbi-abahu» o n q) ↔ o := by
  constructor
  · intro a
    exact (a n h (Nat.le_refl _)).2.1
  · intro e q hq le
    simp [covered,e]
    omega

theorem emptyBoundary (c n k : Nat) (h : 0<n) (le : n≤c) :
    ¬covered «rabbi-abahu» True c (n-k) ↔ n≤k := by
  simp [covered]
  omega

end Talmud.OpenJugs
