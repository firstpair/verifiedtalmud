import VerifiedTalmud.Catalog

/-!
SOURCE: Bava Batra 160a:1-2. Rabbi Ḥanina ben Gamliel accepts a tied document signed inside because it can become ordinary.
MODEL: Compare only signature placement. Include standard documents and the proposed conversion exception.
-/
namespace Talmud.ConvertibleWriting
open Catalog

def test (v : Person) (tied inside : Prop) := v=«rabbi-hanina-b-gamliel» ∧ ((tied ↔ ¬inside) ∨ (tied ∧ inside))

theorem exception (t i : Prop) :
    (test «rabbi-hanina-b-gamliel» t i ∧ ¬(t ↔ ¬i)) ↔ t ∧ i := by
  simp [test] at * <;> grind

theorem convert (t i : Prop) (p : test «rabbi-hanina-b-gamliel» t i) :
    ¬test «rabbi-hanina-b-gamliel» False i ↔ t ∧ ¬i := by
  simp [test] at * <;> grind

end Talmud.ConvertibleWriting
