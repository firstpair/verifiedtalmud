import VerifiedTalmud.Catalog

namespace Talmud.ZakkaiCup
open Catalog

/- SOURCE: Megillah 27b:19–20.
MODELING: Two bequests reported in barrels. A hypothetical retained quantity tracks possible overlap. Neither a growth trajectory nor causal effects of observance are postulated. -/

def record (subject : Person) (received left : Nat) :=
  subject = «rabbi-zakkai» ∧ received = 300 ∧ left = 3000
def account (received left kept other : Nat) :=
  kept ≤ received ∧ left = kept + other

theorem bounds {r l : Nat} (h : record «rabbi-zakkai» r l) (other : Nat) :
    (∃ k, account r l k other) ↔ 2700 ≤ other ∧ other ≤ 3000 := by
  unfold record at h
  constructor
  · rintro ⟨k,a,b⟩
    omega
  · intro le
    exact ⟨l-other,by unfold account; omega⟩

theorem lowerEnd {r l k n : Nat} (h : record «rabbi-zakkai» r l)
    (a : account r l k n) : n = 2700 ↔ k = r := by
  unfold record at h
  unfold account at a
  omega

theorem tenfold {r l : Nat} (h : record «rabbi-zakkai» r l) :
    l = 10*r ∧ (∃ n, account r l 0 n) ∧ (∃ n, account r l r n) := by
  unfold record at h
  exact ⟨by omega,⟨l,by unfold account; omega⟩,⟨l-r,by unfold account; omega⟩⟩

end Talmud.ZakkaiCup
