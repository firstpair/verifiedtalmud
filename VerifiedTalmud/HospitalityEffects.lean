import VerifiedTalmud.Catalog

namespace Talmud.HospitalityEffects
open Catalog
set_option autoImplicit false

def effects (m i b r : Prop) := (m ∧ i ∧ (m → b) ∧ (i → r))

theorem paired (m i b r : Prop) (x : effects m i b r) : b ∧ r := by
  unfold effects at *
  grind

theorem independence : ¬(∀ m i b r : Prop, (m → b) → (i → r) → m → r) := by
 intro h
 exact h True False True False (by simp) (by simp) trivial

end Talmud.HospitalityEffects
