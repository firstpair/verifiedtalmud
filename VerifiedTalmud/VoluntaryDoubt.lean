import VerifiedTalmud.Catalog

namespace Talmud.VoluntaryDoubt
open Catalog
set_option autoImplicit false

/-! SOURCE habitual practice versus permission. Count consecutive
days starting with the exceptional day after Yom Kippur. -/
def permits (p : Person) (doubt : Prop) := p = «rabbi-eliezer-b-hyrcanus» ∨ doubt
def observed (p : Person) (day : Nat) := p = «bava-b-buta» ∧ 0 < day

theorem not_equivalent (d : Prop) (n : Nat) :
    (permits «rabbi-eliezer-b-hyrcanus» d ∧ ¬observed «bava-b-buta» n) ↔ n = 0 := by
  simp [permits,observed]

theorem no_inference :
    ¬∃ f : Prop → Prop, ∀ d n, (f (permits «rabbi-eliezer-b-hyrcanus» d) ↔
      observed «bava-b-buta» n) := by
  rintro ⟨f,h⟩
  have a := h False 0
  have b := h False 1
  simp [observed] at a b
  exact a b

theorem compatible_wait (n : Nat) (possible : Prop) :
    (observed «bava-b-buta» n → possible) ↔ n = 0 ∨ possible := by
  unfold observed
  grind

end Talmud.VoluntaryDoubt
