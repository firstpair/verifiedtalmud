import VerifiedTalmud.Catalog

/-!
SOURCE: Sanhedrin 93a:6. Rav and Shmuel give distinct explanations of the three men’s deaths. Rabbi Yoḥanan instead describes migration and a family.
MODEL: Take the two early death explanations as exclusive alternatives to a later family in the land, comparing consequences without choosing a historical reconstruction.
-/
namespace Talmud.FurnaceAftermath
open Catalog

def test (v : Person) (early envy family : Prop) := v=«rav» ∧ early ∧ envy ∧ ¬family ∨ v=«shmuel-(amora)» ∧ early ∧ ¬envy ∧ ¬family ∨ v=«rabbi-yochanan-b-napacha» ∧ ¬early ∧ family

theorem criterion (e f : Prop) :
    (∀ c : Prop, test «rav» e c f ∨ test «shmuel-(amora)» e c f) ↔ e ∧ ¬f := by
  constructor
  · intro h
    have k := h True
    simp [test,«rav»,«shmuel-(amora)»,«rabbi-yochanan-b-napacha»] at k <;> grind
  · intro h c
    simp [test,«rav»,«shmuel-(amora)»,«rabbi-yochanan-b-napacha»] <;> grind

theorem boundary (e c f : Prop) :
    test «rav» e c f ∨ test «shmuel-(amora)» e c f ∨ test «rabbi-yochanan-b-napacha» e c f ↔ (e ↔ ¬f) := by
  simp [test,«rav»,«shmuel-(amora)»,«rabbi-yochanan-b-napacha»] at * <;> grind

end Talmud.FurnaceAftermath
