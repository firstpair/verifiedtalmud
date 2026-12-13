import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Nazir 5:1:2. Rabbi Yirmeya includes intended ordinary status followed by the utterance of a burnt offering.
MODEL: Compare the scope of the proposed mistaken-dedication rule with the narrower view requiring some dedicatory intention. Hold an actual dedication formula fixed. Let e be an error and i underlying dedicatory intent.
-/
namespace Talmud.MistakenDedicationScope
open Catalog

def test (v : Person) (e i q : Prop) := v=«rabbi-yirmeyah» ∧ (e ∧ (q → i))

theorem criterion (e i : Prop) :
    test «rabbi-yirmeyah» e i False ∧ ¬test «rabbi-yirmeyah» e i True ↔ e ∧ ¬i := by
  simp [test] at * <;> grind

theorem boundary (e q : Prop) :
    (test «rabbi-yirmeyah» e True q ↔ test «rabbi-yirmeyah» e False q) ↔ ¬e ∨ ¬q := by
  simp [test] at * <;> grind

end Talmud.MistakenDedicationScope
