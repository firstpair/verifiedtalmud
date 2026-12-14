import VerifiedTalmud.Catalog

namespace Talmud.HumanPatronArgument
open Catalog

/- SOURCE: Jerusalem Talmud Berakhot 9:1:19.
MODELING: Formalize the argument from Rav's release as reported by Pinhas. Test the analogical step to the divine case independently of its theological truth. -/

def reported (p : Person) (human : Prop) := p=rav ∧ human

def inference (p : Person) (human : Prop) (divine : Prop) := p=«rabbi-pinchas» ∧ (human → divine)

theorem necessaryBridge (human : Prop) (divine : Prop) : reported rav human → (¬divine ↔ ¬inference «rabbi-pinchas» human divine) := by
  unfold reported inference at *
  grind

theorem notAConverse (human : Prop) : ¬human → inference «rabbi-pinchas» human True ∧ inference «rabbi-pinchas» human False := by
  unfold inference at *
  grind

end Talmud.HumanPatronArgument
