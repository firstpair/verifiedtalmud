import VerifiedTalmud.Catalog

namespace Talmud.TwoFieldSequences
open Catalog

/- SOURCE: Bekhorot 38b:13–15.
MODELING: In the reconstructed clause hold all other requirements fixed and test field type and sequence, with distinct dates. This formalizes the reading of a text rather than a clinical test. -/

def account (moist : Nat) (dry : Nat) (rain : Prop) (passes : Prop) := passes ↔ rain ∧ moist<dry

def sequenceOnly (moist : Nat) (dry : Nat) (passes : Prop) := passes ↔ moist<dry

theorem omittedFieldRestriction (moist : Nat) (dry : Nat) (rain : Prop) (passes : Prop) : account moist dry rain passes → (¬sequenceOnly moist dry passes ↔ ¬rain ∧ moist<dry) := by
  unfold account sequenceOnly at *
  grind

theorem reversingSequence (moist : Nat) (dry : Nat) (rain : Prop) (passes : Prop) : moist≠dry → account moist dry rain passes → (account dry moist rain (¬passes) ↔ rain) := by
  unfold account at *
  grind

end Talmud.TwoFieldSequences
