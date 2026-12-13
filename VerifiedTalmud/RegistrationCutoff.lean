import VerifiedTalmud.Catalog

/-!
SOURCE: Pesachim 89a:22-23. Abaye limits Rabbi Shimon’s later deadline to withdrawal. Registration closes at slaughter for everyone.
MODEL: Use exclusive deadlines with slaughter no later than application.
-/
namespace Talmud.RegistrationCutoff
open Catalog

def test (v : Person) (withdraw : Prop) (slaughter application time : Nat) := v=«shimon-bar-yochai» ∧ ((withdraw ∧ time<application) ∨ (¬withdraw ∧ time<slaughter))

theorem gap (s a t : Nat) :
    (test «shimon-bar-yochai» True s a t ∧ ¬test «shimon-bar-yochai» False s a t) ↔ s≤t ∧ t<a := by
  simp [test] at * <;> grind

theorem existsWindow (s a : Nat) :
    (∃ t, test «shimon-bar-yochai» True s a t ∧ ¬test «shimon-bar-yochai» False s a t) ↔ s<a := by
  constructor
  · rintro ⟨t,h⟩; rw [gap] at h; omega
  · intro h; exact ⟨s,(gap s a s).mpr ⟨Nat.le_refl s,h⟩⟩

end Talmud.RegistrationCutoff
