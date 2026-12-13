import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Megillah 1:1:10. Nahman son of Rabbi Samuel bar Nahman infers a work prohibition and Rabbi’s public planting supplies the challenge.
MODEL: Test compatibility if the public act was permitted and falls within the proposed work ban. Keep the separate inferences about mourning and fasting fixed.
-/
namespace Talmud.NahmanWorkObjection
open Catalog

def test (v w : Person) (b p a : Prop) := v=«nahman-b-rebbi-samuel-b-nahmani» ∧ w=«rabi» ∧ (¬(b ∧ p ∧ a))

theorem criterion (p a : Prop) :
    (test «nahman-b-rebbi-samuel-b-nahmani» «rabi» False p a ∧ ¬test «nahman-b-rebbi-samuel-b-nahmani» «rabi» True p a) ↔ p ∧ a := by
  simp [test,«nahman-b-rebbi-samuel-b-nahmani»,«rabi»] at * <;> grind

theorem boundary (b p a : Prop) (h : test «nahman-b-rebbi-samuel-b-nahmani» «rabi» b p a) (q : b) :
    (p → ¬a) ∧ (a → ¬p) ∧ ¬test «nahman-b-rebbi-samuel-b-nahmani» «rabi» b True True := by
  simp [test,«nahman-b-rebbi-samuel-b-nahmani»,«rabi»] at * <;> grind

end Talmud.NahmanWorkObjection
