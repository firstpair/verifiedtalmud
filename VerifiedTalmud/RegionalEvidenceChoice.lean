import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Ketubot 1:1:16. Rabbi Yirmeyah proposes the Judean custom for Galilee, answered by local standards.
MODEL: Compare the imported and local practices. Use g for Galilee, j and l for satisfaction of the respective Judean and Galilean conventions.
-/
namespace Talmud.RegionalEvidenceChoice
open Catalog

def test (v : Person) (g j l : Prop) := v=«rabbi-yirmeyah» ∧ (j ∧ ¬((g ∧ l) ∨ (¬g ∧ j)))

theorem criterion (g j l : Prop) :
    test «rabbi-yirmeyah» g j l ↔ g ∧ j ∧ ¬l := by
  simp [test] at * <;> grind

theorem boundary (g j l : Prop) (h : test «rabbi-yirmeyah» g j l) :
    ¬test «rabbi-yirmeyah» g l j ∧ ¬test «rabbi-yirmeyah» False j l ∧ test «rabbi-yirmeyah» True (¬l) (¬j) := by
  simp [test] at * <;> grind

end Talmud.RegionalEvidenceChoice
