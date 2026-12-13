import VerifiedTalmud.Catalog

namespace Talmud.CaptivityException
open Catalog

/- SOURCE: Ketubot 51b:8–10.
MODELING: Test Rav's objection from the promised return in captivity against a general exclusion and the reply treating captivity separately. Concern marks the premise of the questioned view. -/

def broad (restored : Prop) (concern : Prop) := concern → ¬restored

def promise (p : Person) (captive : Prop) (restored : Prop) := p=rav ∧ (captive → restored)

def limited (captive : Prop) (restored : Prop) (concern : Prop) := concern ∧ ¬captive → ¬restored

theorem whereTheObjectionBites (captive : Prop) (restored : Prop) (concern : Prop) : promise rav captive restored → captive → concern → ¬broad restored concern := by
  unfold broad promise at *
  grind

theorem reconciliation (captive : Prop) (restored : Prop) (concern : Prop) : promise rav captive restored → limited captive restored concern → concern → (restored ↔ captive) := by
  unfold promise limited at *
  grind

end Talmud.CaptivityException
