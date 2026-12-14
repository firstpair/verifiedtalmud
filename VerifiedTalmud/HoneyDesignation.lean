import VerifiedTalmud.Catalog

namespace Talmud.HoneyDesignation
open Catalog

/- SOURCE: Bava Batra 80b:7–9.
MODELING: Compare the affirmative food-intention clause accepted on Abaye's reading with Rava's proposed negative text. Leave liquid intention and other reports separate. -/

def literal (p : Person) (intends : Prop) (food : Prop) := p=abaye ∧ (intends → food)

def revision (p : Person) (intends : Prop) (food : Prop) := p=rava ∧ (intends → ¬food)

theorem testingByDesignation (intends : Prop) (food : Prop) : intends → (literal abaye intends food ↔ ¬revision rava intends food) := by
  unfold literal revision at *
  grind

theorem absenceOfDesignation (intends : Prop) (food : Prop) : (literal abaye intends food ∧ revision rava intends food ↔ ¬intends) ∧ (¬intends → literal abaye intends False ∧ revision rava intends True) := by
  unfold literal revision at *
  grind

end Talmud.HoneyDesignation
