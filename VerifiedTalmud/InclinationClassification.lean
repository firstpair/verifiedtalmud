import VerifiedTalmud.Catalog

/-!
SOURCE: Berakhot 61b:2. Rabbi Yose the Galilean distinguishes three classes by which inclinations govern.
MODEL: Model the two extremes as exclusive and the intermediate as ruled by both. The classifications track governance, not the existence of an inclination.
-/
namespace Talmud.InclinationClassification
open Catalog

def test (v : Person) (g e r m b : Prop) := v=«rabbi-yose-hagelili» ∧ ((r ↔ g ∧ ¬e) ∧ (m ↔ g ∧ e) ∧ (b ↔ ¬g ∧ e))

theorem criterion (g e r m b : Prop) (h : test «rabbi-yose-hagelili» g e r m b) :
    (r ∨ m ∨ b) ↔ g ∨ e := by
  simp [test] at * <;> grind

theorem boundary (g e r m b : Prop) (h : test «rabbi-yose-hagelili» g e r m b) :
    (g ↔ r ∨ m) ∧ (e ↔ b ∨ m) ∧ ¬(r ∧ b) := by
  simp [test] at * <;> grind

end Talmud.InclinationClassification
