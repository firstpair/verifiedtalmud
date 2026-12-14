import VerifiedTalmud.Catalog

namespace Talmud.SpeechAndBirth
open Catalog

/- SOURCE: Sanhedrin 110b:12.
MODELING: Preserve the unspecified assignment of the thresholds to Hiyya and Shimon. Use a common chronology. -/

def positions (a b : Person) (birth speech time : Nat) (x y : Prop) := a=«rabbi-chiyya» ∧ b=«rabbi-shimon-b-rabbi» ∧ (((x ↔ birth≤time) ∧ (y ↔ speech≤time)) ∨ ((x ↔ speech≤time) ∧ (y ↔ birth≤time)))

theorem disagreementInterval (birth : Nat) (speech : Nat) (time : Nat) : birth≤speech → ∀ a b : Prop, positions «rabbi-chiyya» «rabbi-shimon-b-rabbi» birth speech time a b → (¬(a ↔ b) ↔ birth≤time ∧ time<speech) := by
  unfold positions at *
  grind

theorem jointAdmission (birth : Nat) (speech : Nat) (time : Nat) : birth≤speech → ∀ a b : Prop, positions «rabbi-chiyya» «rabbi-shimon-b-rabbi» birth speech time a b → (a ∧ b ↔ speech≤time) := by
  unfold positions at *
  grind

end Talmud.SpeechAndBirth
