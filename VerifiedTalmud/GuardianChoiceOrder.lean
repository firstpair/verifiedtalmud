import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Pesachim 8:1:8. Rabbi Ḥiyya gives priority to the first offering for double enrollment, contrasted with the minor orphan’s choice.
MODEL: Compare two distinct completion times with consent to either choice for the minor.
-/
namespace Talmud.GuardianChoiceOrder
open Catalog

def test (v : Person) (m : Prop) (a b c : Nat) := v=«rabbi-chiyya» ∧ ((c=a ∨ c=b) ∧ (¬m → c≤a ∧ c≤b))

theorem criterion (a b c : Nat) :
    test «rabbi-chiyya» False a b c ↔ c=min a b := by
  simp [test] at * <;> omega

theorem boundary (a b c : Nat) (h : a≠b) :
    test «rabbi-chiyya» True a b c ∧ ¬test «rabbi-chiyya» False a b c ↔ c=max a b := by
  simp [test] at * <;> omega

end Talmud.GuardianChoiceOrder
