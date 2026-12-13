import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Avodah Zarah 4:1:9. Rabbi Hiyya’s denial of nullification for scattered stones is juxtaposed with a proposed method and a distinction about thrown stones.
MODEL: Assign opposite answers to two classes without assigning the direction of the terse reconciliation. t and u denote thrown status of samples, x and y their nullifiability under a uniform rule.
-/
namespace Talmud.ScatteredStoneContexts
open Catalog

def test (v : Person) (t u x y : Prop) := v=«rabbi-chiyya» ∧ (((t ↔ u) ↔ (x ↔ y)))

theorem criterion (t u x y : Prop) (q : test «rabbi-chiyya» t u x y) (k : x) (l : ¬y) :
    ¬(t ↔ u) ∧ test «rabbi-chiyya» u t True False := by
  simp [test] at * <;> grind

theorem boundary (t u x y z : Prop) (a : test «rabbi-chiyya» t u x y) (b : test «rabbi-chiyya» t u x z) :
    (y ↔ z) ∧ ¬test «rabbi-chiyya» t u (¬x) z := by
  simp [test] at * <;> grind

end Talmud.ScatteredStoneContexts
