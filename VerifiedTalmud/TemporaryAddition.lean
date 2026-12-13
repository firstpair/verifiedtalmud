import VerifiedTalmud.Catalog

/-!
SOURCE: Shabbat 125b:13. Rabbi Yoḥanan locates the dispute only in extension of an existing temporary covering.
MODEL: Track initial construction separately from additions across two proposed steps. A prior structure is assumed only where specified.
-/
namespace Talmud.TemporaryAddition
open Catalog

def test (v : Person) (existing addition : Prop) := v=«rabbi-yochanan-b-napacha» ∧ existing ∧ addition

theorem notRetroactive (x y : Prop) :
    (test «rabbi-yochanan-b-napacha» (x ∨ y) True ∧ ¬test «rabbi-yochanan-b-napacha» x True) ↔ ¬x ∧ y := by
  simp [test] at * <;> grind

theorem composition (x a b : Prop) :
    (test «rabbi-yochanan-b-napacha» x a ∧ test «rabbi-yochanan-b-napacha» (x ∨ a) b) ↔ test «rabbi-yochanan-b-napacha» x (a ∧ b) := by
  simp [test] at * <;> grind

end Talmud.TemporaryAddition
