import VerifiedTalmud.Catalog

/-!
SOURCE: Sanhedrin 15b:12. Rabbi Yoshiya gives ten to a hundred, Rabbi Yonatan a hundred up to a tribal majority.
MODEL: Numerical ranges only, taking ten and a hundred inclusively and stopping short of a strict tribal majority. No adjudication.
-/
namespace Talmud.CityPopulationBounds
open Catalog

def test (v : Person) (tribe count : Nat) := if v=«rabbi-yoshiah» then 10≤count ∧ count≤100 else 100≤count ∧ 2*count≤tribe

theorem overlap (t n : Nat) :
    (test «rabbi-yoshiah» t n ∧ test «rabbi-yonatan» t n) ↔ n=100 ∧ 200≤t := by
  simp [test,«rabbi-yoshiah»,«rabbi-yonatan»] at * <;> omega

theorem whole (t : Nat) :
    ¬test «rabbi-yonatan» t t ∧ (test «rabbi-yoshiah» t t ↔ 10≤t ∧ t≤100) := by
  simp [test,«rabbi-yoshiah»,«rabbi-yonatan»] at * <;> omega

end Talmud.CityPopulationBounds
