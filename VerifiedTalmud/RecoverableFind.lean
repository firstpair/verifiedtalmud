import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Bava Metzia 2:1:2. Rabbi Yoḥanan reports Rabbi Shimon ben Yehotzadak’s distinction between loss to an owner and loss to everyone.
MODEL: Compare the quoted publicity test with complete inaccessibility, without generalizing all cases of despair.
-/
namespace Talmud.RecoverableFind
open Catalog

def test (v : Person) (lost available : Prop) := (v=«rabbi-yochanan-b-napacha» ∨ v=«rabbi-shimon-b-yehotsadak») ∧ lost ∧ available

theorem availability (l a : Prop) :
    (l ∧ ¬test «rabbi-yochanan-b-napacha» l a) ↔ l ∧ ¬a := by
  simp [test,«rabbi-yochanan-b-napacha»,«rabbi-shimon-b-yehotsadak»] at * <;> grind

theorem pool (l a b : Prop) :
    (test «rabbi-shimon-b-yehotsadak» l (a ∨ b) ↔ test «rabbi-yochanan-b-napacha» l a ∨ test «rabbi-yochanan-b-napacha» l b) := by
  simp [test,«rabbi-yochanan-b-napacha»,«rabbi-shimon-b-yehotsadak»] at * <;> grind

end Talmud.RecoverableFind
