import VerifiedTalmud.Catalog

namespace Talmud.HospitalityRank
open Catalog
set_option autoImplicit false

def rank (p : Person) (h s : Nat) := p=«rabbi-yochanan-b-napacha» ∧ h=s ∨ p=«rav-dimi-of-nehardea» ∧ s<h

theorem shared (h s : Nat) : (rank «rabbi-yochanan-b-napacha» h s ∨ rank «rav-dimi-of-nehardea» h s) ↔ s≤h := by
  have distinct : «rabbi-yochanan-b-napacha» ≠ «rav-dimi-of-nehardea» := by decide
  unfold rank at *
  grind

theorem divergence (h s : Nat) (x : rank «rabbi-yochanan-b-napacha» h s) : ¬rank «rav-dimi-of-nehardea» h s ∧ rank «rav-dimi-of-nehardea» (h+1) s := by
  have distinct : «rabbi-yochanan-b-napacha» ≠ «rav-dimi-of-nehardea» := by decide
  unfold rank at *
  grind

end Talmud.HospitalityRank
