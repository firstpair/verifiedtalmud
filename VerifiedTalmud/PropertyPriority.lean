import VerifiedTalmud.Catalog

namespace Talmud.PropertyPriority
open Catalog

/- SOURCE: Bava Metzia 33a:10–11.
MODELING: Rav’s legal priority and his warning concern different things. Model the warning as conditional on insistence, without inferring impoverishment from entitlement. -/

def warningRule (p : Person) (insistent : Prop) (impoverished : Prop) := p=rav ∧ (insistent → impoverished)

def overread (entitled : Prop) (impoverished : Prop) := entitled → impoverished

theorem differentAntecedents (entitled : Prop) (insistent : Prop) (impoverished : Prop) : warningRule rav insistent impoverished ∧ ¬overread entitled impoverished ↔ entitled ∧ ¬insistent ∧ ¬impoverished := by
  unfold warningRule overread at *
  grind

theorem noConverse (entitled : Prop) (impoverished : Prop) : entitled → impoverished → warningRule rav True impoverished ∧ warningRule rav False impoverished := by
  unfold warningRule at *
  grind

end Talmud.PropertyPriority
