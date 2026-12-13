import VerifiedTalmud.Catalog

namespace Talmud.AccoLineage
open Catalog

/- SOURCE: Jerusalem Talmud Gittin 1:2:7.
MODELING: The encounter reported of Rabbi. Use the son’s explanation as a defeater of automatic transmission, not a complete law of status. -/

def encounter (p : Person) (father : Prop) (disqualified : Prop) := p=rabi ∧ father ∧ disqualified

def effect (disqualified : Prop) (son : Prop) := disqualified → ¬son

theorem defeatedInference (father : Prop) (disqualified : Prop) (son : Prop) : encounter rabi father disqualified → effect disqualified son → ¬(father → son) := by
  unfold encounter effect at *
  grind

theorem qualifiedRule (father : Prop) (disqualified : Prop) (son : Prop) : encounter rabi father disqualified → effect disqualified son → ((father ∧ ¬disqualified) → son) ∧ ¬son := by
  unfold encounter effect at *
  grind

end Talmud.AccoLineage
