import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Chagigah 1:1:20. Rabbi Ila relates bringing to capacity to appear while Rabbi Zeira raises a posthumous obligation by analogy.
MODEL: For an offering already set aside compare personal capacity alone against the proposed survival of the duty. Keep the analogy conditional and distinguish the heirs from the original owner.
-/
namespace Talmud.HeirFestivalAnalogy
open Catalog

def test (v : Person) (c a : Prop) := c ∨ (v=«rav-zera» ∧ a)

theorem criterion (c a : Prop) :
    (test «rav-zera» c a ∧ ¬test «rabbi-ila-jerusalem» c a) ↔ ¬c ∧ a := by
  simp [test,«rabbi-ila-jerusalem»,«rav-zera»] at * <;> grind

theorem boundary (c a : Prop) (q : test «rav-zera» c a) :
    (test «rav-zera» c (¬a) ↔ test «rabbi-ila-jerusalem» c a) ∧ (¬c → a) := by
  simp [test,«rabbi-ila-jerusalem»,«rav-zera»] at * <;> grind

end Talmud.HeirFestivalAnalogy
