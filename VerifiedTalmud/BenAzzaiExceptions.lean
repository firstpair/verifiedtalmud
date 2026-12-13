import VerifiedTalmud.Catalog

namespace Talmud.BenAzzaiExceptions
open Catalog

/- SOURCE: Zevachim 11b:17.
MODELING: Read ben Azzai's addition as extending the two named exceptions by the burnt offering. Test validity only. Credit toward the owner's obligation is a separate question. The installation name is left unidentified. -/

def ordinary (passover : Prop) (sinOffering : Prop) (accepted : Prop) := accepted ↔ ¬passover ∧ ¬sinOffering

def addition (p : Person) (passover : Prop) (sinOffering : Prop) (burnt : Prop) (accepted : Prop) := p=«shimon-b-azzai» ∧ (accepted ↔ ¬passover ∧ ¬sinOffering ∧ ¬burnt)

theorem scopeOfTheAddition (passover : Prop) (sinOffering : Prop) (burnt : Prop) (accepted : Prop) : ¬(ordinary passover sinOffering accepted ↔ addition «shimon-b-azzai» passover sinOffering burnt accepted) ↔ burnt ∧ ¬passover ∧ ¬sinOffering := by
  unfold ordinary addition at *
  grind

theorem commonRejection (passover : Prop) (sinOffering : Prop) (burnt : Prop) (accepted : Prop) : ordinary passover sinOffering accepted ∧ addition «shimon-b-azzai» passover sinOffering burnt accepted ∧ ¬accepted ↔ ¬accepted ∧ (passover ∨ sinOffering) := by
  unfold ordinary addition at *
  grind

end Talmud.BenAzzaiExceptions
