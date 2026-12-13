import VerifiedTalmud.Catalog

namespace Talmud.EffectOfMaamar
open Catalog

/- SOURCE: Jerusalem Talmud Kiddushin 1:1:28–30.
MODELING: Represent full acquisition as including exclusion of brothers. Contrast the initial partial-effect reading with Rabbi Shimon's all-or-nothing alternatives and Rabbi Elazar ben Arakh's full acquisition. -/

def limited (completed : Prop) (brothersBarred : Prop) := ¬completed ∧ brothersBarred

def choices (p : Person) (completed : Prop) (brothersBarred : Prop) := p=«shimon-bar-yochai» ∧ ((completed ∧ brothersBarred) ∨ (¬completed ∧ ¬brothersBarred))

def full (p : Person) (completed : Prop) (brothersBarred : Prop) := p=«rabbi-elazar-b-arakh» ∧ completed ∧ brothersBarred

theorem meaningOfTheBar (completed : Prop) (brothersBarred : Prop) : brothersBarred → (choices «shimon-bar-yochai» completed brothersBarred ↔ full «rabbi-elazar-b-arakh» completed brothersBarred) ∧ (choices «shimon-bar-yochai» completed brothersBarred ↔ ¬limited completed brothersBarred) := by
  unfold limited choices full at *
  grind

theorem remainingPossibility (completed : Prop) (brothersBarred : Prop) : choices «shimon-bar-yochai» completed brothersBarred ∧ ¬full «rabbi-elazar-b-arakh» completed brothersBarred ↔ ¬completed ∧ ¬brothersBarred := by
  unfold choices full at *
  grind

end Talmud.EffectOfMaamar
