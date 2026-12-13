import VerifiedTalmud.Catalog

namespace Talmud.TurnipQualifications
open Catalog

/- SOURCE: Berakhot 44b:21–23.
MODELING: Compare the conditions assigned to an old saying, not medical effects. Track separately the absent ingredients cited by Abaye and Rava and Shmuel's fuel condition. -/

def abayeCase (p : Person) (meat : Prop) := p=abaye ∧ ¬meat

def ravaCase (p : Person) (wine : Prop) := p=rava ∧ ¬wine

def shmuelCase (p : Person) (wood : Prop) := p=«shmuel-(amora)» ∧ ¬wood

theorem thirdExplanation (meat : Prop) (wine : Prop) (wood : Prop) : meat → wine → (abayeCase abaye meat ∨ ravaCase rava wine ∨ shmuelCase «shmuel-(amora)» wood ↔ ¬wood) := by
  unfold abayeCase ravaCase shmuelCase at *
  grind

theorem soleAgreement (meat : Prop) (wine : Prop) (wood : Prop) : ¬(abayeCase abaye meat ↔ ravaCase rava wine) → ¬((abayeCase abaye meat ↔ shmuelCase «shmuel-(amora)» wood) ↔ (ravaCase rava wine ↔ shmuelCase «shmuel-(amora)» wood)) ∧ ((abayeCase abaye meat ↔ shmuelCase «shmuel-(amora)» wood) ↔ (meat ↔ wood)) := by
  unfold abayeCase ravaCase shmuelCase at *
  grind

end Talmud.TurnipQualifications
