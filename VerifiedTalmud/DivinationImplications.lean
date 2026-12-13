import VerifiedTalmud.Catalog

/-!
SOURCE: Nedarim 32a:12-13. Rabbi’s measure-for-measure warning and the adjacent teaching about refraining give implications in opposite cases.
MODEL: Let d denote divining, h harm and a admission to the inner partition. The second implication belongs to the adjacent teaching of Ahava. This is a logical comparison of teachings and imposes no converse.
-/
namespace Talmud.DivinationImplications
open Catalog

def test (v : Person) (d h a : Prop) := v=«rabi» ∧ ((d → h) ∧ (¬d → a))

theorem criterion (d h a : Prop) (q : test «rabi» d h a) :
    h ∨ a := by
  simp [test] at * <;> grind

theorem boundary (d h a : Prop) (q : test «rabi» d h a) :
    test «rabi» (¬d) h a ↔ h ∧ a := by
  simp [test] at * <;> grind

end Talmud.DivinationImplications
