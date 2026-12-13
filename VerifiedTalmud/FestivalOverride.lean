import VerifiedTalmud.Catalog

namespace Talmud.FestivalOverride
open Catalog

/- SOURCE: Shabbat 133a:13.
MODELING: Ashi counts positive rest as an additional festival obligation. Test only this bar to displacement by another positive command. -/

def bar (p : Person) (rest : Prop) (ban : Prop) (overrideAllowed : Prop) := p=«rav-ashi» ∧ (rest ∧ ban → ¬overrideAllowed)

theorem inferMissingComponent (rest : Prop) (ban : Prop) (overrideAllowed : Prop) : bar «rav-ashi» rest ban overrideAllowed → ban → overrideAllowed → ¬rest := by
  unfold bar at *
  grind

theorem noGeneralOverride  : bar «rav-ashi» False True True ∧ bar «rav-ashi» False True False := by
  unfold bar at *
  grind

end Talmud.FestivalOverride
