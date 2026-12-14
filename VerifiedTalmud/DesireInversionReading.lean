import VerifiedTalmud.Catalog

/-!
SOURCE: Sukkah 52b:6. Rabbi Yohanan describes an inversion between indulgence and ensuing satisfaction.
MODEL: Model the two contrasted states as a literary antithesis over two independent cases. No physiological generalization.
-/
namespace Talmud.DesireInversionReading
open Catalog

def test (v : Person) (i s : Prop) := v=«rabbi-yochanan-b-napacha» ∧ ((i ↔ ¬s))

theorem criterion (i s j t : Prop) (q : test «rabbi-yochanan-b-napacha» i s) (h : test «rabbi-yochanan-b-napacha» j t) :
    (i ↔ j) ↔ (s ↔ t) := by
  simp [test] at * <;> grind

theorem boundary (i s : Prop) (q : test «rabbi-yochanan-b-napacha» i s) :
    ¬test «rabbi-yochanan-b-napacha» i i ∧ test «rabbi-yochanan-b-napacha» (¬i) (¬s) := by
  simp [test] at * <;> grind

end Talmud.DesireInversionReading
