import VerifiedTalmud.Catalog

/-!
SOURCE: Moed Katan 20b:1-3. Rabbi Hiyya’s response to distant news supports counting part of one day as the whole.
MODEL: Test positive elapsed time within a day split into integral units, comparing completion with a strict full day demand. Keep Ahiyya distinct.
-/
namespace Talmud.DistantNewsPartialDay
open Catalog

def test (v : Person) (d x : Nat) := v=«rabbi-chiyya» ∧ (0<x ∧ x≤d)

theorem criterion (d x : Nat) :
    test «rabbi-chiyya» d x ∧ ¬(d≤x) ↔ 0<x ∧ x<d := by
  simp [test] at * <;> grind

theorem boundary (d x y : Nat) (q : test «rabbi-chiyya» d x) (_h : test «rabbi-chiyya» d y) :
    test «rabbi-chiyya» d (x+y) ↔ y≤d-x := by
  simp [test] at * <;> grind

end Talmud.DistantNewsPartialDay
