import VerifiedTalmud.Catalog

namespace Talmud.LearningBeforeReflection
open Catalog

/- SOURCE: Avodah Zarah 19a:9–10.
MODELING: Rava prescribes learning before reflection while allowing recitation without retention or comprehension. Compare a hypothetical requirement of both faculties before proceeding. -/

def sequence (p : Person) (learned : Nat) (reflects : Nat) := p=rava ∧ learned<reflects

def stricter (learned : Nat) (reflects : Nat) (remembers : Prop) (understands : Prop) := learned<reflects ∧ remembers ∧ understands

theorem excessCondition (learned : Nat) (reflects : Nat) (remembers : Prop) (understands : Prop) : sequence rava learned reflects → (¬stricter learned reflects remembers understands ↔ ¬remembers ∨ ¬understands) := by
  unfold sequence stricter at *
  grind

theorem independentOrder (learned : Nat) (reflects : Nat) (remembers : Prop) (understands : Prop) : reflects≤learned → remembers → understands → ¬sequence rava learned reflects ∧ ¬stricter learned reflects remembers understands := by
  unfold sequence stricter at *
  grind

end Talmud.LearningBeforeReflection
