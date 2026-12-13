import VerifiedTalmud.Catalog

namespace Talmud.ExodusAtNight
open Catalog

/- SOURCE: Jerusalem Talmud Berakhot 1:6:3.
MODELING: Rav’s separate thanksgiving supplies the Exodus mention. Model the full section and that formula as independently sufficient, not exhaustive. -/

def route (p : Person) (thanks : Prop) (mention : Prop) := p=rav ∧ (thanks → mention)

def sectionRule (full : Prop) (mention : Prop) := full → mention

theorem noCompletionInference (full : Prop) (thanks : Prop) (mention : Prop) : route rav thanks mention → thanks → ¬full → mention ∧ ¬(mention → full) := by
  unfold route at *
  grind

theorem omissionTest (full : Prop) (thanks : Prop) (mention : Prop) : route rav thanks mention → sectionRule full mention → ¬mention → ¬thanks ∧ ¬full := by
  unfold route sectionRule at *
  grind

end Talmud.ExodusAtNight
