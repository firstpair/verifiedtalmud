import VerifiedTalmud.Catalog

/-!
SOURCE: Ketubot 39b:9-10. Rabbi Yose son of Rabbi Yehuda retains a one-maneh marriage contract despite the prior fine and the restriction on dismissal.
MODEL: The sages rely on the legal bar to dismissal while the other account also considers pressure leading to departure. Model a safeguard of one hundred dinars when the relevant risk exists and no separate amount otherwise.
-/
namespace Talmud.ContractDespiteFine
open Catalog

def test (v : Person) (d p q : Prop) (n : Nat) := v=«rabbi-yose-b-yehudah» ∧ (((d ∨ p ∧ q) ∧ n=100 ∨ ¬(d ∨ p ∧ q) ∧ n=0))

theorem criterion (d p : Prop) :
    test «rabbi-yose-b-yehudah» d p True 100 ∧ test «rabbi-yose-b-yehudah» d p False 0 ↔ ¬d ∧ p := by
  simp [test] at * <;> grind

theorem boundary (d p : Prop) (m n : Nat) (h : test «rabbi-yose-b-yehudah» d p True m) (k : test «rabbi-yose-b-yehudah» d p False n) :
    n≤m ∧ (m≠n → m-n=100) := by
  simp [test] at * <;> grind

end Talmud.ContractDespiteFine
