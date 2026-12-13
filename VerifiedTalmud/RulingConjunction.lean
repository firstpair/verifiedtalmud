import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Horayot 2:1:2. Eleazar requires competence. The analogies with court and public are limited by the priest's own error.
MODEL: one inadvertent episode. The subject issues a qualifying ruling only if competent. Others' rulings and acts cannot fill either personal role.
-/
namespace Talmud.RulingConjunction
open Catalog

def personal (v : Person) (competent ruled acted : Prop) :=
  v = «rabbi-elazar-b-pedat» ∧ competent ∧ ruled ∧ acted

def aggregate (competent ruled acted otherRule otherAct : Prop) :=
  (competent ∧ ruled ∨ otherRule) ∧ (acted ∨ otherAct)

theorem substitution (c r a x y : Prop) :
    (aggregate c r a x y ∧ ¬personal «rabbi-elazar-b-pedat» c r a) ↔
    ((x ∧ ¬(c ∧ r)) ∧ (a ∨ y)) ∨ ((y ∧ ¬a) ∧ (c ∧ r ∨ x)) := by
  simp [aggregate,personal]
  grind

theorem ownDecision (c r a : Prop) :
    personal «rabbi-elazar-b-pedat» c r a ↔ ∀ x y, aggregate c r a x y := by
  simp [personal,aggregate]
  constructor
  · grind
  · intro h
    have := h False False
    grind

theorem competenceMatters (r a : Prop) :
    ¬(personal «rabbi-elazar-b-pedat» True r a ↔
      personal «rabbi-elazar-b-pedat» False r a) ↔ r ∧ a := by
  simp [personal]

end Talmud.RulingConjunction
