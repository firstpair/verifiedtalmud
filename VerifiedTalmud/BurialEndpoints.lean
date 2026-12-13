import VerifiedTalmud.Catalog

namespace Talmud.BurialEndpoints
open Catalog

/- SOURCE: Jerusalem Talmud Pesachim 8:8:3.
MODELING: Measure elapsed time after death. Model the initial reading of Rabbi’s end at burial and compare the Sages’ end of day. The later discussion questions whether the earlier contrast really extends beyond day one. -/

def restricted (p : Person) (burial t : Nat) := p = rabi ∧ t < burial

theorem shorter (b d : Nat) :
    (∃ t, t < d ∧ ¬restricted rabi b t) ↔ b < d := by
  simp only [restricted,eq_self,true_and]
  constructor
  · rintro ⟨_,_,_⟩
    omega
  · exact fun h => ⟨b,h,by omega⟩

theorem longer (b d : Nat) :
    (∃ t, restricted rabi b t ∧ d ≤ t) ↔ d < b := by
  simp only [restricted,eq_self,true_and]
  constructor
  · rintro ⟨_,_,_⟩
    omega
  · exact fun h => ⟨d,h,by omega⟩

def capped (burial day t : Nat) := t < min burial day

theorem dusk (b d : Nat) :
    (¬restricted rabi b d ∧ ¬ capped b d d) ↔ b ≤ d := by
  simp [restricted,capped]
  <;> omega

theorem discriminating (b d : Nat) :
    (∀ t, restricted rabi b t ↔ capped b d t) ↔ b ≤ d := by
  constructor
  · intro h
    have k := h d
    simp [restricted,capped] at k
    <;> omega
  · intro h t
    simp [restricted,capped]
    <;> omega

end Talmud.BurialEndpoints
