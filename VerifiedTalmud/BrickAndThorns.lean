import VerifiedTalmud.Catalog

namespace Talmud.BrickAndThorns
open Catalog

/- SOURCE: Shabbat 7a:6–7.
MODELING: Compare the top of a brick with two obstacles in the public domain. Assume exclusive kinds, ordinary brick if neither. Apply the three-handbreadth qualification to each inclusion. Track only public status at the top, without the face case. -/

def early (p : Person) (height : Nat) (thorns : Prop) (filth : Prop) := p=abaye ∧ height<3 ∧ ¬thorns ∧ ¬filth

def middle (p : Person) (height : Nat) (filth : Prop) := p=«rav-hiyya-b-rav» ∧ height<3 ∧ ¬filth

def late (p : Person) (height : Nat) := p=«rav-ashi» ∧ height<3

theorem intermediateExtension (height : Nat) (thorns : Prop) (filth : Prop) : ¬(thorns ∧ filth) → (middle «rav-hiyya-b-rav» height filth ∧ ¬early abaye height thorns filth ↔ height<3 ∧ thorns) := by
  unfold early middle at *
  grind

theorem finalExtension (height : Nat) (thorns : Prop) (filth : Prop) : (late «rav-ashi» height ∧ ¬middle «rav-hiyya-b-rav» height filth ↔ height<3 ∧ filth) ∧ (early abaye height thorns filth → middle «rav-hiyya-b-rav» height filth ∧ late «rav-ashi» height) := by
  unfold early middle late at *
  grind

end Talmud.BrickAndThorns
