import VerifiedTalmud.Catalog

/-!
SOURCE: Yoma 12a:9-11. Abaye proposes a service in the eight garments for the replacement after the morning offering.
MODEL: Track morning service, a distinctive belt, or the proposed combination of eight garments and service as candidate inauguration routes.
-/
namespace Talmud.ReplacementInaugurationRoutes
open Catalog

def test (v : Person) (m b g s : Prop) := v=«abaye» ∧ (m ∨ b ∨ g ∧ s)

theorem criterion (m b g s : Prop) :
    test «abaye» m b g s ∧ ¬test «abaye» m b False s ↔ ¬m ∧ ¬b ∧ g ∧ s := by
  simp [test] at * <;> grind

theorem boundary (m g s : Prop) :
    (test «abaye» m True g s ↔ test «abaye» m False g s) ↔ m ∨ g ∧ s := by
  simp [test] at * <;> grind

end Talmud.ReplacementInaugurationRoutes
