import VerifiedTalmud.Catalog

namespace Talmud.PersonalRefusal
open Catalog

/- SOURCE: Yevamot 45a:12–14.
MODELING: Rav's ruling and personal response test the proposed bridge from lineage eligibility to obligatory consent in the individual case. -/

def exchange (p : Person) (eligible : Prop) (consent : Prop) := p=rav ∧ eligible ∧ ¬consent

def bridge (eligible : Prop) (obligation : Prop) := eligible → obligation

def duty (consent : Prop) (obligation : Prop) := obligation → consent

theorem compatibilityCost (eligible : Prop) (consent : Prop) (obligation : Prop) : exchange rav eligible consent → bridge eligible obligation → ¬duty consent obligation := by
  unfold exchange bridge duty at *
  grind

theorem refusalWithoutReversal (eligible : Prop) (consent : Prop) (obligation : Prop) : exchange rav eligible consent → duty consent obligation → ¬obligation ∧ eligible ∧ ¬bridge eligible obligation := by
  unfold exchange bridge duty at *
  grind

end Talmud.PersonalRefusal
