import VerifiedTalmud.Catalog

namespace Talmud.TarfonBound
open Catalog

/- SOURCE: Jerusalem Talmud Bava Kamma 2:7:1.
MODELING: Amounts are in half-units. For a loss of n units, half damages are n half-units and full damages are twice that. Express Tarfon’s second comparison by a lower bound from foot damage, under an independent ceiling of full damages. -/

def comparison (p : Person) (foot horn : Nat) :=
  p = «rabbi-tarfon» ∧ foot ≤ horn
def cap (source target : Nat) := target ≤ source

theorem uniqueAmount (n x : Nat) :
    (comparison «rabbi-tarfon» (2*n) x ∧ x ≤ 2*n) ↔ x = 2*n := by
  simp [comparison]
  <;> omega

theorem tension (n : Nat) :
    (∃ x, comparison «rabbi-tarfon» (2*n) x ∧ cap n x) ↔ n = 0 := by
  simp only [comparison,cap,eq_self,true_and]
  constructor
  · rintro ⟨_,_,_⟩
    omega
  · exact fun h => ⟨0,by omega,by omega⟩

theorem weakerPremise (n : Nat) (h : n > 0) :
    ∃ x, cap n x ∧ n ≤ x ∧ ¬ comparison «rabbi-tarfon» (2*n) x := by
  exact ⟨n,Nat.le_refl _,Nat.le_refl _,by simp [comparison]; omega⟩

theorem recover (n x : Nat) (tar : comparison «rabbi-tarfon» (2*n) x)
    (bound : x ≤ 2*n) (y : Nat) (sage : cap n y) (floor : n ≤ y) :
    x - y = n := by
  unfold comparison at tar
  unfold cap at sage
  omega

end Talmud.TarfonBound
