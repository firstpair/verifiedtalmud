import VerifiedTalmud.Catalog

namespace Talmud.MidianPresence
open Catalog

/- SOURCE: Nedarim 65a:1.
MODELING: Test Rav Nahman’s derivation from Moses in Midian. Distinguish the locale in this example from personal presence in the general rule. -/

def exampleRule (p : Person) (midian : Prop) (released : Prop) := p=«rav-nachman-b-yaakov» ∧ (released → midian)

def presence (present : Prop) (released : Prop) := (released → present)

theorem bridgeCondition (midian : Prop) (present : Prop) (released : Prop) : exampleRule «rav-nachman-b-yaakov» midian released → (midian → present) → presence present released := by
  unfold exampleRule presence at *
  grind

theorem localeInsufficient  : exampleRule «rav-nachman-b-yaakov» True True ∧ ¬presence False True := by
  unfold exampleRule presence at *
  grind

end Talmud.MidianPresence
