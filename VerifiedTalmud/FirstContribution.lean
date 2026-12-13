import VerifiedTalmud.Catalog

namespace Talmud.FirstContribution
open Catalog

/- SOURCE: Jerusalem Talmud Shekalim 3:3:1–2.
MODELING: Model the household of Gamliel as a beneficiary, without attributing a doctrine to him. A draw from either of two heaps can cover both. Priority of the household coin is modeled by the first draw carrying it. Assume one heap per draw. -/

def preferred (house : Person) (index : Nat) :=
  house = «rabban-gamliel» ∧ index = 1
def covered (draws : Nat) := 0 < draws

theorem gap (n k : Nat) (h : 0 < k) (kbound : k ≤ n) :
    (covered n ∧ ¬preferred «rabban-gamliel» k) ↔ 1 < k := by
  simp [preferred,covered]
  <;> omega

theorem possible (n : Nat) :
    (∃ k, 0 < k ∧ k ≤ n ∧ covered n ∧ ¬preferred «rabban-gamliel» k) ↔ 2 ≤ n := by
  constructor
  · rintro ⟨k,p,l,z⟩
    have := (gap n k p l).mp z
    omega
  · exact fun h => ⟨2,by decide,h,(gap n 2 (by decide) h).mpr (by decide)⟩

theorem noCoverageTest :
    ¬∃ test : Prop → Prop, ∀ k : Nat, 1 ≤ k → k ≤ 2 →
      (test (covered 2) ↔ preferred «rabban-gamliel» k) := by
  rintro ⟨f,h⟩
  have a := h 1 (by decide) (by decide)
  have b := h 2 (by decide) (by decide)
  simp [preferred] at a b
  contradiction

end Talmud.FirstContribution
