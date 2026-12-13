import VerifiedTalmud.Catalog
import VerifiedTalmud.UshaWitness
/-! 2:1:1–2. The Jerusalem discussion allows one witness for recognition. Contrast the pair in the separate Bavli account without conflating identification with direct observation of the moon. Attribute the language of the question to the discussion, not to the proposed reordering by Yonah. -/
namespace Talmud.RecognitionThreshold
open Catalog

def accepted (known : Prop) (n : Nat) := known ∨ 1 ≤ n
theorem gap (n : Nat) : accepted False n ∧ ¬UshaWitness.enough «rav-pappa» n ↔ n = 1 := by
  simp [accepted,UshaWitness.enough]; omega
theorem arrival (t u : Nat) (h : UshaWitness.account «rabbi-nehorai» t u) :
    accepted False t ∧ UshaWitness.enough «rav-pappa» (t+u) := by
  have := h.2; exact ⟨.inr (by omega),(UshaWitness.pair _ _ h).1⟩
theorem discriminate (t u : Nat) (h : UshaWitness.account «rabbi-nehorai» t u) :
    accepted False t ∧ ¬UshaWitness.enough «rav-pappa» t ↔ UshaWitness.ashi «rav-ashi» t u := by
  rw [gap,UshaWitness.location _ _ h]

end Talmud.RecognitionThreshold
