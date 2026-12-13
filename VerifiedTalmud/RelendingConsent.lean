import VerifiedTalmud.Catalog

namespace Talmud.RelendingConsent
open Catalog

/- SOURCE: Jerusalem Talmud Ketubot 9:5:3.
MODELING: Use Ila’s report of Yannai to distinguish authorized subloan. Combine the later exception for unauthorized change with the contractual waiver example. Hold natural loss fixed. -/

def liable (r p : Person) (waiver changed consent : Prop) := r=«rabbi-ila-jerusalem» ∧ p=«rabbi-yannai» ∧ (¬waiver ∨ (changed ∧ ¬consent))

theorem gap (w c : Prop) : liable «rabbi-ila-jerusalem» «rabbi-yannai» w c False ∧ ¬liable «rabbi-ila-jerusalem» «rabbi-yannai» w c True ↔ w ∧ c := by
  unfold liable at *
  grind

theorem limitCase (c a : Prop) : liable «rabbi-ila-jerusalem» «rabbi-yannai» True c a ↔ c ∧ ¬a := by
  unfold liable at *
  grind

end Talmud.RelendingConsent
