import VerifiedTalmud.Catalog

namespace Talmud.PluralFromDispute
open Catalog

/- SOURCE: Pesachim 15a:8–10.
MODELING: Interpret Nahman's reported explanation of the plural as reference to a dispute. Compare counting authorities mentioned with counting authorities supporting a result. -/

def reading (p : Person) (eliezer : Prop) (joshua : Prop) (plural : Prop) := p=«rav-nachman-b-yaakov» ∧ plural ∧ ¬(eliezer ↔ joshua)

def joint (eliezer : Prop) (joshua : Prop) (plural : Prop) := plural → eliezer ∧ joshua

theorem pluralWithoutUnanimity (eliezer : Prop) (joshua : Prop) (plural : Prop) : reading «rav-nachman-b-yaakov» eliezer joshua plural → (eliezer ∨ joshua) ∧ ¬joint eliezer joshua plural := by
  unfold reading joint at *
  grind

theorem noPreferredSide (eliezer : Prop) (joshua : Prop) (plural : Prop) : reading «rav-nachman-b-yaakov» eliezer joshua plural → reading «rav-nachman-b-yaakov» (¬eliezer) (¬joshua) plural := by
  unfold reading at *
  grind

end Talmud.PluralFromDispute
