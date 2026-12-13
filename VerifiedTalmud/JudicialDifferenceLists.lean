import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Sanhedrin 4:7:6. Rabbi Ḥiyya counts eleven distinctions and Rabbi Yose ben Ḥanina thirteen against a base list of nine.
MODEL: Treat the lists as successive augmentations in the discussion and count distinct additions without identifying uncertain subdivisions.
-/
namespace Talmud.JudicialDifferenceLists
open Catalog

def test (v : Person) (a b n : Nat) := (v=«rabbi-chiyya» ∧ 9+a=11 ∧ n=9+a) ∨ (v=«rabbi-yose-b-chanina» ∧ 9+a+b=13 ∧ n=9+a+b)

theorem criterion (a b x y : Nat) (h : test «rabbi-chiyya» a b x) (k : test «rabbi-yose-b-chanina» a b y) :
    a=b ∧ y-x=b ∧ 2*x=y+9 := by
  simp [test,«rabbi-chiyya»,«rabbi-yose-b-chanina»] at * <;> grind

theorem boundary (a b x y : Nat) (h : test «rabbi-chiyya» a b x) (k : test «rabbi-yose-b-chanina» a b y) :
    a=2 ∧ b=2 ∧ y-9=4 := by
  simp [test,«rabbi-chiyya»,«rabbi-yose-b-chanina»] at * <;> grind

end Talmud.JudicialDifferenceLists
