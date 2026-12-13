import VerifiedTalmud.Catalog

namespace Talmud.SharedBenefitSigns
open Catalog

/- SOURCE: Jerusalem Talmud Berakhot 9:2:25.
MODELING: Zeira’s three public-benefit examples. Compare the stated occasions with an economic-only selection, not with an exhaustive blessing rule. -/

def occasions (p : Person) (cheap : Prop) (plenty : Prop) (river : Prop) := p=«rav-zera» ∧ (cheap ∨ plenty ∨ river)

def economic (cheap : Prop) (plenty : Prop) := cheap ∨ plenty

theorem riverContribution (cheap : Prop) (plenty : Prop) (river : Prop) : occasions «rav-zera» cheap plenty river ∧ ¬economic cheap plenty ↔ river ∧ ¬cheap ∧ ¬plenty := by
  unfold occasions economic at *
  grind

theorem coincidence (cheap : Prop) (plenty : Prop) (river : Prop) : (occasions «rav-zera» cheap plenty river ↔ economic cheap plenty) ↔ (river → economic cheap plenty) := by
  unfold occasions economic at *
  grind

end Talmud.SharedBenefitSigns
