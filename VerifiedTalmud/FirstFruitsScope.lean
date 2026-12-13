import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Shabbat 19:1:2. Rabbi Yohanan questions the universality of Rabbi Eliezer’s disagreement from the need for a special analogy.
MODEL: Model the premise that a universal rule makes a special derivation unnecessary unless the underlying case independently needs proof.
-/
namespace Talmud.FirstFruitsScope
open Catalog

def test (v w : Person) (u a n : Prop) := v=«rabbi-yochanan-b-napacha» ∧ w=«rabbi-eliezer-b-hyrcanus» ∧ ((u ∧ ¬a → ¬n))

theorem criterion (u a n : Prop) (q : test «rabbi-yochanan-b-napacha» «rabbi-eliezer-b-hyrcanus» u a n) (h : n) :
    (u → a) ∧ (¬a → ¬u) := by
  simp [test,«rabbi-yochanan-b-napacha»,«rabbi-eliezer-b-hyrcanus»] at * <;> grind

theorem boundary (a n : Prop) :
    test «rabbi-yochanan-b-napacha» «rabbi-eliezer-b-hyrcanus» True a n ∧ test «rabbi-yochanan-b-napacha» «rabbi-eliezer-b-hyrcanus» False a n ↔ a ∨ ¬n := by
  simp [test,«rabbi-yochanan-b-napacha»,«rabbi-eliezer-b-hyrcanus»] at * <;> grind

end Talmud.FirstFruitsScope
