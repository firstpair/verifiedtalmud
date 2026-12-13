import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Beitzah 4:1:5. Rabbi restricts the concern to figs or grapes while Rabbi Yohanan’s account places split dates in the incident.
MODEL: Use only a necessary species condition, with dates distinct from both. No general decision about all stages of drying.
-/
namespace Talmud.DryingFruitLimit
open Catalog

def test (v w : Person) (d f g m : Prop) := v=«rabi» ∧ w=«rabbi-yochanan-b-napacha» ∧ ((m → f ∨ g) ∧ (d → ¬f ∧ ¬g))

theorem criterion (d f g m : Prop) (q : test «rabi» «rabbi-yochanan-b-napacha» d f g m) (k : d) :
    ¬m ∧ ¬test «rabi» «rabbi-yochanan-b-napacha» d f g True := by
  simp [test,«rabi»,«rabbi-yochanan-b-napacha»] at * <;> grind

theorem boundary (d f g : Prop) :
    test «rabi» «rabbi-yochanan-b-napacha» d f g True ∧ test «rabi» «rabbi-yochanan-b-napacha» d f g False ↔ ¬d ∧ (f ∨ g) := by
  simp [test,«rabi»,«rabbi-yochanan-b-napacha»] at * <;> grind

end Talmud.DryingFruitLimit
