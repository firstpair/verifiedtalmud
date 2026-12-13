import VerifiedTalmud.Catalog

namespace Talmud.LayerGrowth
open Catalog

/- SOURCE: Jerusalem Orlah 1:3:1,17.
MODELING: Use Rav Bivi’s paired specimens as an estimate by the
difference between the retained and detached specimens, assuming a
common baseline and no unrelated variation. Compare two possible
denominators for the one-in-two-hundred test without choosing one. -/

def estimate (reporter : Person) (removed retained gain : Nat) :=
  reporter = «rav-bivi» ∧ retained = removed + gain

def initial (base gain : Nat) := 0 < base ∧ base ≤ 200*gain
def finalSize (total gain : Nat) := 0 < total ∧ total ≤ 200*gain

theorem identifiable (x y : Nat) :
    (∃ d, estimate «rav-bivi» x y d) ↔ x ≤ y := by
  constructor
  · rintro ⟨d,_,e⟩
    omega
  · exact fun h => ⟨y-x,rfl,by omega⟩

theorem normalize (x y d : Nat) (h : estimate «rav-bivi» x y d) (p : 0 < x) :
    finalSize y d ↔ x ≤ 199*d := by
  unfold estimate at h
  unfold finalSize
  omega

theorem disagreement (x y d : Nat) (h : estimate «rav-bivi» x y d) (p : 0 < x) :
    (initial x d ∧ ¬ finalSize y d) ↔ 199*d < x ∧ x ≤ 200*d := by
  rw [normalize x y d h p]
  unfold initial
  omega

theorem leastGain (x y d : Nat) (h : estimate «rav-bivi» x y d) (p : 0 < x) :
    (finalSize y d ∧ ∀ g, g < d → ¬ finalSize (x+g) g) ↔
      d = (x+198)/199 := by
  rw [normalize x y d h p]
  unfold finalSize
  constructor
  · rintro ⟨u,k⟩
    have := k (d-1)
    omega
  · intro k
    exact ⟨by omega,fun g hg => by omega⟩

theorem sameBias (x y d bias : Nat) :
    estimate «rav-bivi» (x+bias) (y+bias) d ↔ estimate «rav-bivi» x y d := by
  simp [estimate]
  omega

end Talmud.LayerGrowth
