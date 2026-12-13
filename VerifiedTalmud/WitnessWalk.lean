import VerifiedTalmud.Catalog

namespace Talmud.WitnessWalk
open Catalog

/- SOURCE: Jerusalem Talmud Rosh Hashanah 2:3:1–3.
MODELING: Compare distances along one direction from a fixed reference boundary, measured in whole cubits. Compare the earlier four-cubit stage with the elder Gamliel’s later allowance. The intervening courtyard rule depends on dimensions not supplied here. -/

def within (p : Person) (d : Nat) := p = «rabban-gamliel-hazaken-(i)» ∧ d ≤ 2000

theorem added (d : Nat) :
    (within «rabban-gamliel-hazaken-(i)» d ∧ ¬d ≤ 4)
      ↔ ∃ k : Nat, k < 1996 ∧ d = 5+k := by
  simp only [within,eq_self,true_and]
  constructor
  · rintro ⟨_,_⟩
    exact ⟨d-5,by omega,by omega⟩
  · rintro ⟨_,_,_⟩
    omega

theorem outward (d e : Nat) (ok : within «rabban-gamliel-hazaken-(i)» d) :
    within «rabban-gamliel-hazaken-(i)» (d+e) ↔ e ≤ 2000-d := by
  simp [within] at *
  <;> omega

theorem span (s : Nat) :
    (∃ left right, within «rabban-gamliel-hazaken-(i)» left ∧
      within «rabban-gamliel-hazaken-(i)» right ∧ s = left+right)
    ↔ s ≤ 4000 := by
  simp only [within,eq_self,true_and]
  constructor
  · rintro ⟨_,_,_,_,_⟩
    omega
  · intro h
    exact ⟨min s 2000,s - min s 2000,by omega,by omega,by omega⟩

end Talmud.WitnessWalk
