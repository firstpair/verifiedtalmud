import VerifiedTalmud.Catalog

namespace Talmud.SupportMetaphor
open Catalog

/- SOURCE: Jerusalem Talmud Ketubot 4:4:6.
MODELING: Test Ishmael’s interpretation of support as recovery against a hypothetical literal staff requirement for someone walking outside. -/

def reading (p : Person) (walking : Prop) (well : Prop) := p=«rabbi-yishmael-b-elisha» ∧ walking ∧ well

def literal (walking : Prop) (staff : Prop) := walking ∧ staff

theorem overinclusion (walking : Prop) (well : Prop) (staff : Prop) : literal walking staff ∧ ¬reading «rabbi-yishmael-b-elisha» walking well ↔ walking ∧ staff ∧ ¬well := by
  unfold reading literal at *
  grind

theorem underinclusion (walking : Prop) (well : Prop) (staff : Prop) : reading «rabbi-yishmael-b-elisha» walking well ∧ ¬literal walking staff ↔ walking ∧ well ∧ ¬staff := by
  unfold reading literal at *
  grind

end Talmud.SupportMetaphor
