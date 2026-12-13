import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Pesachim 8:8:8. Rabbi Yohanan and Rabbi Hoshaia differ over shaving for private-domain doubt.
MODEL: Use the bracketed non-Passover reading. Test implications conditional on applying the quoted correspondence to the same case.
-/
namespace Talmud.PrivateDoubtAnalogy
open Catalog

def test (v : Person) (s t : Prop) := (s ↔ t) ∧ (v=«rabbi-yochanan-b-napacha» ∧ ¬s ∨ v=«rabbi-oshaya» ∧ s)

theorem criterion (s t : Prop) :
    (test «rabbi-yochanan-b-napacha» s t ∨ test «rabbi-oshaya» s t) ↔ (s ↔ t) := by
  simp [test,«rabbi-yochanan-b-napacha»,«rabbi-oshaya»] at * <;> grind

theorem boundary (s t : Prop) (h : test «rabbi-yochanan-b-napacha» s t ∨ test «rabbi-oshaya» s t) :
    (test «rabbi-oshaya» s t ↔ t) ∧ (test «rabbi-yochanan-b-napacha» s t ↔ ¬t) := by
  simp [test,«rabbi-yochanan-b-napacha»,«rabbi-oshaya»] at * <;> grind

end Talmud.PrivateDoubtAnalogy
