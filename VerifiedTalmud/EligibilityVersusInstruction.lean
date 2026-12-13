import VerifiedTalmud.Catalog

namespace Talmud.EligibilityVersusInstruction
open Catalog

/- SOURCE: Pesachim 78b:15–16.
MODELING: Distinguish Rav's reading of a prospective ban with retrospective acceptance from Natan's continuing requirement of personal fitness. Hold the other conditions fixed. -/

def retrospective (p : Person) (fit : Prop) (done : Prop) (fulfilled : Prop) := p=rav ∧ (fulfilled ↔ done ∧ fit)

def eligible (p : Person) (fit : Prop) (fulfilled : Prop) := p=«rabbi-natan-habavli» ∧ (fulfilled → fit)

theorem separateConstraints (fit : Prop) (done : Prop) (fulfilled : Prop) : retrospective rav fit done fulfilled → eligible «rabbi-natan-habavli» fit fulfilled ∧ (fulfilled → done) := by
  unfold retrospective eligible at *
  grind

theorem prospectiveBanCannotDecide (fit : Prop) (done : Prop) (fulfilled : Prop) : fit → retrospective rav fit done fulfilled → (¬fulfilled ↔ ¬done) := by
  unfold retrospective at *
  grind

end Talmud.EligibilityVersusInstruction
