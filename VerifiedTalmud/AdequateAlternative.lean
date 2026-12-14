import VerifiedTalmud.Catalog

namespace Talmud.AdequateAlternative
open Catalog

/- SOURCE: Yevamot 21a:1–3.
MODELING: Distinguish mere availability of an alternative from its fulfilling the same mitzva in the proposed reply to Lakish. -/

def broad (available : Prop) (overrideRule : Prop) := available → ¬overrideRule

def limited (p : Person) (available : Prop) (fulfills : Prop) (overrideRule : Prop) := p=«rabbi-shimon-b-lakish» ∧ (available ∧ fulfills → ¬overrideRule)

theorem gap (available : Prop) (fulfills : Prop) (overrideRule : Prop) : limited «rabbi-shimon-b-lakish» available fulfills overrideRule ∧ ¬broad available overrideRule ↔ available ∧ ¬fulfills ∧ overrideRule := by
  unfold broad limited at *
  grind

theorem equivalenceTest (available : Prop) (fulfills : Prop) : (∀ x : Prop, broad available x ↔ limited «rabbi-shimon-b-lakish» available fulfills x) ↔ (available → fulfills) := by
  unfold broad limited
  constructor
  · intro h
    specialize h True
    grind
  · grind

end Talmud.AdequateAlternative
