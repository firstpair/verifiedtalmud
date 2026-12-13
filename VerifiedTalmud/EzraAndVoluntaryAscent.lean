import VerifiedTalmud.Catalog

namespace Talmud.EzraAndVoluntaryAscent
open Catalog

/- SOURCE: Kiddushin 69b:3–5.
MODELING: Use the second reading in which both disputants can accept prior separation by Ezra. Assume that within the two explanations choice and compulsion are exclusive and exhaustive. No broader claim about descent. -/

def abayeCase (p : Person) (organized : Prop) (voluntary : Prop) := p=abaye ∧ organized ∧ voluntary

def ravaCase (p : Person) (organized : Prop) (compelled : Prop) := p=rava ∧ organized ∧ compelled

def contrast (voluntary : Prop) (compelled : Prop) := voluntary ↔ ¬compelled

theorem compatibleOrganization (organized : Prop) (voluntary : Prop) (compelled : Prop) : contrast voluntary compelled → ((abayeCase abaye organized voluntary ∨ ravaCase rava organized compelled) ↔ organized) := by
  unfold abayeCase ravaCase contrast at *
  grind

theorem whatSeparationCannotShow (organized : Prop) : organized → abayeCase abaye organized True ∧ ¬ravaCase rava organized False ∧ ravaCase rava organized True ∧ ¬abayeCase abaye organized False := by
  unfold abayeCase ravaCase at *
  grind

end Talmud.EzraAndVoluntaryAscent
