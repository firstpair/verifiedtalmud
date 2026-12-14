import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Sanhedrin 1:2:11. Rabbi Yohanan distinguishes opening monthly deliberations with the senior member from annual intercalation beginning at the side.
MODEL: Read the side as the junior end following his example. Use one-based ranks from senior to junior within the same hypothetical panel.
-/
namespace Talmud.IntercalationOpeningRank
open Catalog

def test (v : Person) (m : Prop) (n x : Nat) := v=«rabbi-yochanan-b-napacha» ∧ (0<n ∧ (m ∧ x=1 ∨ ¬m ∧ x=n))

theorem criterion (n x : Nat) :
    test «rabbi-yochanan-b-napacha» True n x ∧ test «rabbi-yochanan-b-napacha» False n x ↔ n=1 ∧ x=1 := by
  simp [test] at * <;> grind

theorem boundary (n x y : Nat) (h : test «rabbi-yochanan-b-napacha» True n x) (k : test «rabbi-yochanan-b-napacha» False n y) :
    y-x+1=n ∧ (x<y ↔ 1<n) := by
  simp [test] at * <;> grind

end Talmud.IntercalationOpeningRank
