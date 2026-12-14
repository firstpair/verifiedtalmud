import VerifiedTalmud.Catalog

namespace Talmud.ExternalConditions
open Catalog

/- SOURCE: Jerusalem Talmud Pesachim 9:3:2.
MODELING: For the second Passover compare the possible broad extension with the passage’s explicit limit, repeated for Ishmael’s reading. Variables describe fulfillment of external conditions alone. -/

def wide (matzah : Prop) (bitter : Prop) (removal : Prop) (week : Prop) := matzah ∧ bitter ∧ removal ∧ week

def limited (p : Person) (matzah : Prop) (bitter : Prop) := p=«rabbi-yishmael-b-elisha» ∧ matzah ∧ bitter

theorem disputedExtensions (matzah : Prop) (bitter : Prop) (removal : Prop) (week : Prop) : limited «rabbi-yishmael-b-elisha» matzah bitter ∧ ¬wide matzah bitter removal week ↔ matzah ∧ bitter ∧ (¬removal ∨ ¬week) := by
  unfold wide limited at *
  grind

theorem noSubstitution (matzah : Prop) (bitter : Prop) (removal : Prop) (week : Prop) : removal → week → (wide matzah bitter removal week ↔ limited «rabbi-yishmael-b-elisha» matzah bitter) ∧ (¬matzah ∨ ¬bitter → ¬limited «rabbi-yishmael-b-elisha» matzah bitter) := by
  unfold wide limited at *
  grind

end Talmud.ExternalConditions
