import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Avodah Zarah 1:2:2. Rav and Shmuel pair contrasting readings of the festival term and the city extension term.
MODEL: Classify explanations by their commitments to witness imagery and adding a limb respectively, opposed to calamity and pregnancy. Ask when a proposed single report can fit the two readings.
-/
namespace Talmud.TwoReadingClusters
open Catalog

def test (v : Person) (w l : Prop) := (v=«rav» ∧ w ∧ l) ∨ (v=«shmuel-(amora)» ∧ ¬w ∧ ¬l)

theorem criterion (w l : Prop) :
    test «rav» w l ∨ test «shmuel-(amora)» w l ↔ (w ↔ l) := by
  simp [test,«rav»,«shmuel-(amora)»] at * <;> grind

theorem boundary (w l : Prop) (h : test «rav» w l ∨ test «shmuel-(amora)» w l) :
    ¬test «rav» w (¬l) ∧ ¬test «shmuel-(amora)» w (¬l) ∧ (test «rav» w l ↔ test «shmuel-(amora)» (¬w) (¬l)) := by
  simp [test,«rav»,«shmuel-(amora)»] at * <;> grind

end Talmud.TwoReadingClusters
