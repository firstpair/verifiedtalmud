import VerifiedTalmud.Catalog

/-!
SOURCE: Moed Katan 13b:3-4. The two interpretations disagree on what Rabbi Yehuda adds to ordinary covering.
MODEL: Use successive levels for a light layer, a dense layer and a pile, numbered one to three. Model cumulative permission and leave the unnamed sides unassigned.
-/
namespace Talmud.FigCoverReadings
open Catalog

def test (v : Person) (b : Prop) (n : Nat) := v=«rabbi-yehudah-b-ilai» ∧ (0<n ∧ n≤3 ∧ (¬b → n≤2))

theorem criterion (n : Nat) :
    test «rabbi-yehudah-b-ilai» True n ∧ ¬test «rabbi-yehudah-b-ilai» False n ↔ n=3 := by
  simp [test] at * <;> grind

theorem boundary (n : Nat) :
    (test «rabbi-yehudah-b-ilai» False n ∧ 1<n) ∨ (test «rabbi-yehudah-b-ilai» True n ∧ 2<n) ↔ n=2 ∨ n=3 := by
  simp [test] at * <;> grind

end Talmud.FigCoverReadings
