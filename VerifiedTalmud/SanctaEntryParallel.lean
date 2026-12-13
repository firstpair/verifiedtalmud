import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Pesachim 9:4:2-3. Rabbi Shimon ties liability for eating to permission for the pure. The discussion conditionally links eating and entry liability.
MODEL: Assume that proposed correspondence for these cases, leaving the identity of the second authority open.
-/
namespace Talmud.SanctaEntryParallel
open Catalog

def test (v : Person) (permitted eating entry : Prop) := v=«shimon-bar-yochai» ∧ (eating ↔ permitted) ∧ (entry ↔ eating)

theorem transfer (p e b : Prop) (h : test «shimon-bar-yochai» p e b) :
    b ↔ p := by
  simp [test] at * <;> grind

theorem recover (p b : Prop) :
    (∃ e : Prop, test «shimon-bar-yochai» p e b) ↔ (p ↔ b) := by
  constructor
  · rintro ⟨e,h⟩; simp [test] at h; grind
  · intro h; exact ⟨p,by simp [test] at * <;> grind⟩

end Talmud.SanctaEntryParallel
