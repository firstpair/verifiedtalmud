import VerifiedTalmud.Catalog

/-!
SOURCE: Bava Metzia 66a:10-12. The first answer attributes the three-year acquisition to Rabbi Yose rather than Rav Naḥman’s revised view.
MODEL: Assume an asmakhta alone and no payment through the term. Use elapsed complete years.
-/
namespace Talmud.ConditionalDefault
open Catalog

def test (v : Person) (years : Nat) := v=«rabbi-yose-b-chalafta» ∧ 3≤years

theorem gap (n : Nat) :
    (test «rabbi-yose-b-chalafta» n ∧ ¬test «rav-nachman-b-yaakov» n) ↔ 3≤n := by
  simp [test,«rabbi-yose-b-chalafta»,«rav-nachman-b-yaakov»] at * <;> grind

theorem cross (a n : Nat) :
    (¬test «rabbi-yose-b-chalafta» a ∧ test «rabbi-yose-b-chalafta» (a+n)) ↔ a<3 ∧ 3-a≤n := by
  simp [test]; omega

end Talmud.ConditionalDefault
