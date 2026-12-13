import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Kiddushin 1:6:2. Rabbi Elazar treats a like-for-like division as original shares and Rabbi Yoḥanan treats even that as purchase.
MODEL: Consider a completed division among brothers and the purchase ground of animal-tithe exemption alone.
-/
namespace Talmud.GoatDivisionPurchase
open Catalog

def test (v : Person) (d c : Prop) := d ∧ (v=«rabbi-yochanan-b-napacha» ∨ v=«rabbi-elazar-b-pedat» ∧ c)

theorem criterion (d c : Prop) :
    test «rabbi-yochanan-b-napacha» d c ∧ ¬test «rabbi-elazar-b-pedat» d c ↔ d ∧ ¬c := by
  simp [test,«rabbi-elazar-b-pedat»,«rabbi-yochanan-b-napacha»] at * <;> grind

theorem boundary (d c : Prop) :
    test «rabbi-elazar-b-pedat» d c ∧ test «rabbi-yochanan-b-napacha» d c ↔ d ∧ c := by
  simp [test,«rabbi-elazar-b-pedat»,«rabbi-yochanan-b-napacha»] at * <;> grind

end Talmud.GoatDivisionPurchase
