import VerifiedTalmud.Catalog

namespace Talmud.NehardeanAlternatives
open Catalog

/- SOURCE: Kiddushin 12b:10.
MODELING: Consider only the two accounts of Rav’s disciplinary classification within the enumerated categories. Form denotes betrothal by intercourse. -/

def limited (p : Person) (form : Prop) (arranged : Prop) := p=rav ∧ form ∧ ¬arranged

def extended (p : Person) (form : Prop) := p=rav ∧ form

theorem exactConflict (form : Prop) (arranged : Prop) : ¬(limited rav form arranged ↔ extended rav form) ↔ form ∧ arranged := by
  unfold limited extended at *
  grind

theorem effectOfArrangement (form : Prop) (arranged : Prop) : (limited rav form arranged → extended rav form) ∧ (limited rav form False ↔ extended rav form) := by
  unfold limited extended at *
  grind

end Talmud.NehardeanAlternatives
