import VerifiedTalmud.Catalog

namespace Talmud.WaterReports
open Catalog

/- SOURCE: Avodah Zarah 30a:13–14.
MODELING: Represent the two reported practices for two household sources only. These describe the stories and do not assess real households. -/

def ravReport (p : Person) (widow : Prop) := p=rav ∧ widow

def shmuelReport (p : Person) (widow : Prop) (alternative : Prop) := p=«shmuel-(amora)» ∧ ¬alternative ∧ ¬widow

theorem agreementIdentifiesAVersion (widow : Prop) (alternative : Prop) : (ravReport rav widow ↔ shmuelReport «shmuel-(amora)» widow alternative) ↔ ¬widow ∧ alternative := by
  unfold ravReport shmuelReport at *
  grind

theorem noCommonAcceptance (widow : Prop) (alternative : Prop) : ¬(ravReport rav widow ∧ shmuelReport «shmuel-(amora)» widow alternative) := by
  unfold ravReport shmuelReport at *
  grind

end Talmud.WaterReports
