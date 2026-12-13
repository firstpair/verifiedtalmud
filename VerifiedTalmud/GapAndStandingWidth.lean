import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Sukkah 1:1:16. Rabbi Yohanan challenges the three-to-four band for want of four. Rav is reported to accept standing majority.
MODEL: Restrict to an opening of at least three handbreadths within the common maximum and compare only strict majorities.
-/
namespace Talmud.GapAndStandingWidth
open Catalog

def test (v : Person) (g s : Nat) := 3≤g ∧ g<s ∧ (v=«rabbi-yochanan-b-napacha» ∧ 4≤s ∨ v=«rav»)

theorem criterion (g s : Nat) :
    test «rabbi-yochanan-b-napacha» g s ↔ test «rav» g s := by
  simp [test,«rabbi-yochanan-b-napacha»,«rav»] at * <;> grind

theorem boundary (g s : Nat) (h : test «rav» g s) :
    test «rabbi-yochanan-b-napacha» g (s-1) ↔ g+1<s := by
  simp [test,«rabbi-yochanan-b-napacha»,«rav»] at * <;> grind

end Talmud.GapAndStandingWidth
