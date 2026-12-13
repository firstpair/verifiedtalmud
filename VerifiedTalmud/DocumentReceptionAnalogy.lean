import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Kiddushin 1:3:12. Rabbi Zeira reports Rabbi Yohanan’s distinction between manumission and divorce documents, with a special explanation of reception for an unborn child.
MODEL: Model the proposed analogy. Let a mean that the document type applies to the recipient and e that the child is treated as part of the mother. Let x mark acceptance, allowing an exception only through e.
-/
namespace Talmud.DocumentReceptionAnalogy
open Catalog

def test (v w : Person) (a e x : Prop) := v=«rav-zera» ∧ w=«rabbi-yochanan-b-napacha» ∧ ((a → x) ∧ (x → a ∨ e))

theorem criterion (a e : Prop) :
    test «rav-zera» «rabbi-yochanan-b-napacha» a e True ∧ test «rav-zera» «rabbi-yochanan-b-napacha» a e False ↔ ¬a ∧ e := by
  simp [test,«rav-zera»,«rabbi-yochanan-b-napacha»] at * <;> grind

theorem boundary (a e x : Prop) (q : test «rav-zera» «rabbi-yochanan-b-napacha» a e x) :
    test «rav-zera» «rabbi-yochanan-b-napacha» a False x ↔ (x ↔ a) := by
  simp [test,«rav-zera»,«rabbi-yochanan-b-napacha»] at * <;> grind

end Talmud.DocumentReceptionAnalogy
