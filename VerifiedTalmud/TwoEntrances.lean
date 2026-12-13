import VerifiedTalmud.Catalog

namespace Talmud.TwoEntrances
open Catalog
set_option autoImplicit false

/- A fixed positive doorway measure in abstract length units. -/
def inside (via : Person) (width distance : Nat) :=
  via = «rav-chisda» ∧ 2*width ≤ distance

theorem least_step (w d k : Nat) :
    inside «rav-chisda» w (d+k) ↔ 2*w-d ≤ k := by
  simp [inside]
  omega

theorem compare (a b : Nat) :
    (∀ d, inside «rav-chisda» b d → inside «rav-chisda» a d) ↔ a ≤ b := by
  constructor
  · intro h
    have := (h (2*b) ⟨rfl,Nat.le_refl _⟩).2
    omega
  · intro h d hd
    have := hd.2
    exact ⟨rfl,by omega⟩

theorem count_insufficient (w : Nat) (positive : w > 0) :
    ¬∃ rule : Nat → Prop, ∀ doors d, rule doors ↔ inside «rav-chisda» w d := by
  rintro ⟨f,h⟩
  have pass := (h 1 (2*w)).mpr ⟨rfl,Nat.le_refl _⟩
  have := ((h 1 0).mp pass).2
  omega

end Talmud.TwoEntrances
