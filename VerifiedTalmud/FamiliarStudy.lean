import VerifiedTalmud.Catalog

namespace Talmud.FamiliarStudy
open Catalog

/- SOURCE: Jerusalem Talmud Shabbat 1:4:15.
MODELING: Limit to legal study, excluding homiletics under Rabbi's rule. Compare two reported provisos to the familiar material rule, without combining them. -/

def broad (p : Person) (law : Prop) := p=rabi ∧ law

def first (law : Prop) (familiar : Prop) (expounds : Prop) := law ∧ familiar ∧ ¬expounds

def second (law : Prop) (familiar : Prop) (mentions : Prop) := law ∧ familiar ∧ ¬mentions

theorem residualPermission (law : Prop) (familiar : Prop) (expounds : Prop) (mentions : Prop) : broad rabi law ∧ ¬first law familiar expounds ∧ ¬second law familiar mentions ↔ law ∧ (¬familiar ∨ expounds ∧ mentions) := by
  unfold broad first second at *
  grind

theorem variantDifference (law : Prop) (familiar : Prop) (expounds : Prop) (mentions : Prop) : ¬(first law familiar expounds ↔ second law familiar mentions) → broad rabi law ∧ familiar ∧ ¬(expounds ↔ mentions) := by
  unfold broad first second at *
  grind

end Talmud.FamiliarStudy
