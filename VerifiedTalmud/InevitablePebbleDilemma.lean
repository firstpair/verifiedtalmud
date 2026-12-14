import VerifiedTalmud.Catalog

/-!
SOURCE: Bava Kamma 19a:15. Rabbi Abba bar Mamal asks whether unavoidable scattering or the actual kick determines the category.
MODEL: For this terrain compare a classifier based on whether ordinary movement suffices and one excluding actual kicks. No recipient or verdict is fixed.
-/
namespace Talmud.InevitablePebbleDilemma
open Catalog

def test (v : Person) (u k s : Prop) := v=«rebbi-abba-b-rebbi-mamal» ∧ (((s ∧ u) ∨ (¬s ∧ ¬k)))

theorem criterion (u k : Prop) :
    test «rebbi-abba-b-rebbi-mamal» u k True ∧ ¬test «rebbi-abba-b-rebbi-mamal» u k False ↔ u ∧ k := by
  simp [test] at * <;> grind

theorem boundary (u k : Prop) :
    (test «rebbi-abba-b-rebbi-mamal» u k True ↔ test «rebbi-abba-b-rebbi-mamal» u k False) ↔ ¬(u ↔ k) := by
  simp [test] at * <;> grind

end Talmud.InevitablePebbleDilemma
