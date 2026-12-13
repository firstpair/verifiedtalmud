import VerifiedTalmud.Catalog

namespace Talmud.BurnedNoteEvidence
open Catalog

/- SOURCE: Bava Kamma 98b:1.
MODELING: Use Rava’s trust answer in a two-channel model. Witnesses can recreate the document while an admission only establishes its contents. Do not infer actual liability. -/

def channels (p : Person) (witnesses : Prop) (trusted : Prop) (known : Prop) (replaceable : Prop) := p=rava ∧ (known ↔ witnesses ∨ trusted) ∧ (replaceable ↔ witnesses)

theorem missingInstrument (witnesses : Prop) (trusted : Prop) (known : Prop) (replaceable : Prop) : channels rava witnesses trusted known replaceable → (known ∧ ¬replaceable ↔ trusted ∧ ¬witnesses) := by
  unfold channels at *
  grind

theorem remedyEffect (witnesses : Prop) (trusted : Prop) (known : Prop) (replaceable : Prop) : channels rava witnesses trusted known replaceable → ¬trusted → (known ↔ replaceable) := by
  unfold channels at *
  grind

end Talmud.BurnedNoteEvidence
