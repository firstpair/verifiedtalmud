import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Berakhot 6:1:4. Rabbi Yoḥanan’s olive is explained by a whole unit despite loss of pit volume.
MODEL: Within the seven kinds compare a net-size test with an independent whole-unit ground for the after-blessing.
-/
namespace Talmud.OliveWholeUnit
open Catalog

def test (v : Person) (w : Prop) (x p t : Nat) := v=«rabbi-yochanan-b-napacha» ∧ (w ∨ p+t≤x)

theorem criterion (x p t : Nat) :
    test «rabbi-yochanan-b-napacha» True x p t ∧ ¬test «rabbi-yochanan-b-napacha» False x p t ↔ x<p+t := by
  simp [test] at * <;> grind

theorem boundary (x p t k : Nat) (h : test «rabbi-yochanan-b-napacha» False x p t) :
    test «rabbi-yochanan-b-napacha» False x (p+k) t ↔ k≤x-(p+t) := by
  simp [test] at * <;> grind

end Talmud.OliveWholeUnit
