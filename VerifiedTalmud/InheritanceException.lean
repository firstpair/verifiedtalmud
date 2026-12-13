import VerifiedTalmud.Catalog

namespace Talmud.InheritanceException
open Catalog

/- SOURCE: Avodah Zarah 64a:11–16.
MODELING: Compare Rav Sheshet's preservation objection with Rav Pappa's special treatment of a convert's undivided inheritance. Retain the explicit boundary at prior possession. -/

def ordinary (p : Person) (preservation : Prop) := p=«rav-sheshet» ∧ preservation

def adjusted (p : Person) (preservation : Prop) (inheritance : Prop) (possessed : Prop) := p=«rav-pappa» ∧ preservation ∧ ¬(inheritance ∧ ¬possessed)

theorem beforePossession (preservation : Prop) (inheritance : Prop) (possessed : Prop) : ordinary «rav-sheshet» preservation ∧ ¬adjusted «rav-pappa» preservation inheritance possessed ↔ preservation ∧ inheritance ∧ ¬possessed := by
  unfold ordinary adjusted at *
  grind

theorem possessionMatters (preservation : Prop) (inheritance : Prop) (possessed : Prop) : possessed → (adjusted «rav-pappa» preservation inheritance possessed ↔ ordinary «rav-sheshet» preservation) := by
  unfold ordinary adjusted at *
  grind

end Talmud.InheritanceException
