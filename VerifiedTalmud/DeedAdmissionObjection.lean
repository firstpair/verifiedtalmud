import VerifiedTalmud.Catalog

/-!
SOURCE: Bava Batra 154b:8-10. Rabbi Zeira invokes Rabbi Yohanan’s exchange with Rabbi Yannai against the reported consensus on admission and authentication.
MODEL: Test the objection assuming one consistent view. Flags c and a denote consensus against the need for authentication and an admission case requiring authentication under the Rabbis. Flag u treats the teacher exchange as supporting that requirement. The parenthetical reading remains unsettled.
-/
namespace Talmud.DeedAdmissionObjection
open Catalog

def test (v w : Person) (c a u : Prop) := v=«rav-zera» ∧ w=«rabbi-yochanan-b-napacha» ∧ ((c → ¬a) ∧ (u → a))

theorem criterion (c u : Prop) :
    (test «rav-zera» «rabbi-yochanan-b-napacha» c True u ∨ test «rav-zera» «rabbi-yochanan-b-napacha» c False u) ↔ ¬(c ∧ u) := by
  simp [test,«rav-zera»,«rabbi-yochanan-b-napacha»] at * <;> grind

theorem boundary (c a : Prop) (q : test «rav-zera» «rabbi-yochanan-b-napacha» c a True) :
    ¬c ∧ a ∧ ¬test «rav-zera» «rabbi-yochanan-b-napacha» True a False := by
  simp [test,«rav-zera»,«rabbi-yochanan-b-napacha»] at * <;> grind

end Talmud.DeedAdmissionObjection
