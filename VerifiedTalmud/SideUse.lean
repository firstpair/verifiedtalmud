import VerifiedTalmud.Catalog

namespace Talmud.SideUse
open Catalog

/- SOURCE: Jerusalem Talmud Sukkah 2:4:5.
MODELING: Use the closing analogy with Simeon ben Eleazar in the Hebrew. English reverses the patronymic. Separate permissibility of side use from structural validity. -/

def sourceRule (p : Person) (animal : Prop) := p=«rabbi-shimon-b-elazar» ∧ animal

def compareRule (animal : Prop) (tree : Prop) := tree ↔ animal

def decision (tree : Prop) (allowed : Prop) := tree → allowed

theorem transferredAllowance (animal : Prop) (tree : Prop) (allowed : Prop) : sourceRule «rabbi-shimon-b-elazar» animal → compareRule animal tree → decision tree allowed → allowed := by
  unfold sourceRule compareRule decision at *
  grind

theorem locationOfConflict (animal : Prop) (tree : Prop) (allowed : Prop) : sourceRule «rabbi-shimon-b-elazar» animal → ¬allowed → ¬compareRule animal tree ∨ ¬decision tree allowed := by
  unfold sourceRule compareRule decision at *
  grind

end Talmud.SideUse
