import VerifiedTalmud.Catalog

/-!
SOURCE: Chullin 109a:1-3. Rabbi’s endorsement of the lenient reading is explained by continuous action, not merely the final stage.
MODEL: Track a single continuity condition over two intervals. Ignore other ingredients and quantities.
-/
namespace Talmud.StirringDuration
open Catalog

def test (v : Person) (initial finalStage : Prop) := v=«rabi» ∧ initial ∧ finalStage

theorem mistake (i f : Prop) :
    f ∧ ¬test «rabi» i f ↔ ¬i ∧ f := by
  simp [test] at * <;> grind

theorem nonidentification :
    ¬∃ rule : Prop → Prop, ∀ i f, (rule f ↔ test «rabi» i f) := by
  rintro ⟨r,h⟩; have p:=h True True; have q:=h False True; simp [test] at p q; contradiction

end Talmud.StirringDuration
