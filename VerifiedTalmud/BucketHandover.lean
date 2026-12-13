import VerifiedTalmud.Catalog

namespace Talmud.BucketHandover
open Catalog

/- SOURCE: Bava Kamma 51b:16–19.
MODELING: Compare the two release points when a second partner begins use before formal transfer of the bucket. Assume both events occur and exemption persists. No identification of namesakes. -/

def early (startUse : Nat) (now : Nat) := startUse≤now

def late (handover : Nat) (now : Nat) := handover≤now

theorem exclusiveInterval (startUse : Nat) (handover : Nat) (now : Nat) : early startUse now ∧ ¬late handover now ↔ startUse≤now ∧ now<handover := by
  unfold early late at *
  grind

theorem distinctReleaseTimes (startUse : Nat) (handover : Nat) : startUse≤handover → ((∃ t : Nat, early startUse t ∧ ¬late handover t) ↔ startUse<handover) := by
  unfold early late
  intro ho
  constructor
  · grind
  · intro h
    exact ⟨startUse, Nat.le_refl _, by omega⟩

end Talmud.BucketHandover
