import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Berakhot 4:5:8. Three pairs of interpretations are transmitted for Rabbi Hiyya and Rabbi Yannai without resolving the speakers.
MODEL: Count first-listed readings assigned to each sage across Moriah, ark and inner room. Assume each contributes exactly one in each pair, without imposing identical order across pairs.
-/
namespace Talmud.PairedTempleInterpretations
open Catalog

def test (v w : Person) (a b : Nat) := v=«rabbi-chiyya» ∧ w=«rabbi-yannai» ∧ (a+b=3)

theorem criterion (a b : Nat) (q : test «rabbi-chiyya» «rabbi-yannai» a b) :
    a≠b ∧ (2≤a ↔ b≤1) := by
  simp [test,«rabbi-chiyya»,«rabbi-yannai»] at * <;> omega

theorem boundary (a b : Nat) (q : test «rabbi-chiyya» «rabbi-yannai» a b) :
    test «rabbi-chiyya» «rabbi-yannai» b a ∧ (0<a ∧ 0<b ↔ a=1 ∨ a=2) := by
  simp [test,«rabbi-chiyya»,«rabbi-yannai»] at * <;> omega

end Talmud.PairedTempleInterpretations
