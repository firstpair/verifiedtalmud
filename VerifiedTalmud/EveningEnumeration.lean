import VerifiedTalmud.Catalog

namespace Talmud.EveningEnumeration
open Catalog

/- SOURCE: Rosh Hashanah 7b:13.
MODELING: Pappa’s evening condition for inclusion among New Years. Delayed means onset only on a later daytime event. -/

def screen (p : Person) (evening : Prop) (counted : Prop) := p=«rav-pappa» ∧ (counted → evening)

def delayRule (evening : Prop) (delayed : Prop) := delayed → ¬evening

theorem excludeDelayed (evening : Prop) (counted : Prop) (delayed : Prop) : screen «rav-pappa» evening counted → delayRule evening delayed → delayed → ¬counted := by
  unfold screen delayRule at *
  grind

theorem omissionAmbiguity  : screen «rav-pappa» True False ∧ screen «rav-pappa» False False := by
  unfold screen at *
  grind

end Talmud.EveningEnumeration
