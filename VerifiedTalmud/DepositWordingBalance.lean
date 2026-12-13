import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Kiddushin 2:1:11. Yoḥanan as reported by Abbahu requires all items still present for the expression everything deposited.
MODEL: Take whole perutot and assume the weaker wording tests only for a residual perutah. Exclude loans.
-/
namespace Talmud.DepositWordingBalance
open Catalog

def test (v : Person) (allItems : Prop) (initial spent : Nat) := v=«rabbi-yochanan-b-napacha» ∧ 1≤initial-spent ∧ (allItems → spent=0)

theorem criterion (i s : Nat) :
    test «rabbi-yochanan-b-napacha» False i s ∧ ¬test «rabbi-yochanan-b-napacha» True i s ↔ 0<s ∧ s<i := by
  simp [test] at * <;> grind

theorem boundary (i s : Nat) (_h : 0<s) :
    test «rabbi-yochanan-b-napacha» False (i+s) s ∧ ¬test «rabbi-yochanan-b-napacha» True (i+s) s ↔ 0<i := by
  simp [test] at * <;> grind

end Talmud.DepositWordingBalance
