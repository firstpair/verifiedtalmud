import VerifiedTalmud.Catalog

/-!
SOURCE: Nedarim 59a:8. Rabbi Yoḥanan assesses the whole crop. Rav Ḥisda questions losing the original exemption.
MODEL: Contrast the stated rule with the implication of the objection, using a retained original quantity and nonnegative growth.
-/
namespace Talmud.OnionTitheBase
open Catalog

def test (v : Person) (seed growth base : Nat) := base=growth+(if v=«rabbi-yochanan-b-napacha» then seed else 0)

theorem gap (s g a b : Nat) (h : test «rabbi-yochanan-b-napacha» s g a) (k : test «rav-chisda» s g b) :
    a-b=s ∧ b≤a := by
  simp [test,«rabbi-yochanan-b-napacha»,«rav-chisda»] at * <;> omega

theorem identify (s g a b : Nat) (h : test «rabbi-yochanan-b-napacha» s g a) (k : test «rav-chisda» s g b) :
    b=g ∧ s+b=a := by
  simp [test,«rabbi-yochanan-b-napacha»,«rav-chisda»] at * <;> omega

end Talmud.OnionTitheBase
