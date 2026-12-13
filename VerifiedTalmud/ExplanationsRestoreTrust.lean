import VerifiedTalmud.Catalog

namespace Talmud.ExplanationsRestoreTrust
open Catalog

/- SOURCE: Jerusalem Talmud Ketubot 2:5:4.
MODELING: Track the two reports of a credible explanation after apparently conflicting statements. Rabbi Ila and Rav each supply a sufficient condition in the respective case. Do not infer necessity. -/

def firstReply (p : Person) (firstChanged : Prop) (firstReason : Prop) (firstTrusted : Prop) := p=«rabbi-ila-jerusalem» ∧ (firstChanged ∧ firstReason → firstTrusted)

def secondReply (p : Person) (secondChanged : Prop) (secondReason : Prop) (secondTrusted : Prop) := p=rav ∧ (secondChanged ∧ secondReason → secondTrusted)

theorem combinedEffect (firstChanged : Prop) (secondChanged : Prop) (firstReason : Prop) (secondReason : Prop) (firstTrusted : Prop) (secondTrusted : Prop) : firstReply «rabbi-ila-jerusalem» firstChanged firstReason firstTrusted → secondReply rav secondChanged secondReason secondTrusted → firstChanged → secondChanged → firstReason → secondReason → (firstTrusted ↔ secondTrusted) := by
  unfold firstReply secondReply at *
  grind

theorem noAutomaticTransfer (firstChanged : Prop) (secondChanged : Prop) (firstReason : Prop) (secondReason : Prop) (firstTrusted : Prop) (secondTrusted : Prop) : firstChanged → secondChanged → firstTrusted → ¬secondTrusted → (firstReply «rabbi-ila-jerusalem» firstChanged firstReason firstTrusted ∧ secondReply rav secondChanged secondReason secondTrusted ↔ ¬secondReason) := by
  unfold firstReply secondReply at *
  grind

end Talmud.ExplanationsRestoreTrust
