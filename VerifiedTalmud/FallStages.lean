import VerifiedTalmud.Catalog

/-!
SOURCE: Bava Kamma 29a:3-6. Abaye separates negligence in stumbling from liability for abandoning a hazard afterward.
MODEL: Represent each rationale as a possible independent ground in its own stage, with other grounds excluded.
-/
namespace Talmud.FallStages
open Catalog

def test (v : Person) (later stumble abandoned : Prop) := v=«abaye» ∧ ((¬later ∧ stumble) ∨ (later ∧ abandoned))

theorem both (s a : Prop) :
    (∀ l : Prop, test «abaye» l s a) ↔ s ∧ a := by
  constructor
  · intro h; have x:=h True; have y:=h False; simp [test] at x y; exact ⟨y,x⟩
  · intro p l; simp [test]; grind

theorem pivotal (s a : Prop) :
    ¬(test «abaye» True s a ↔ test «abaye» False s a) ↔ ¬(s ↔ a) := by
  simp [test] at * <;> grind

end Talmud.FallStages
