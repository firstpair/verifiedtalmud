import VerifiedTalmud.Catalog

namespace Talmud.CraftsmanTrust
open Catalog

/- SOURCE: Pesachim 55b:11–12.
MODELING: Compare the calendar answer reported by Pappa with the trust-based alternative. Restrict comparison to the intermediate days where the second explanation applies. Festival false denotes the fourteenth. -/

def calendar (p : Person) (festival : Prop) := p=«rav-pappa» ∧ ¬festival

def risk (trust : Prop) := ¬trust

theorem distinctiveSetting (festival : Prop) (trust : Prop) : festival → (¬(calendar «rav-pappa» festival ↔ risk trust) ↔ ¬trust) := by
  unfold calendar risk at *
  grind

theorem commonRefusal (festival : Prop) (trust : Prop) : ¬calendar «rav-pappa» festival ∧ ¬risk trust ↔ festival ∧ trust := by
  unfold calendar risk at *
  grind

end Talmud.CraftsmanTrust
