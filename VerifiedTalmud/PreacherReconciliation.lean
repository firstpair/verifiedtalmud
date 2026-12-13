import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Sotah 1:4:3. Zevadiah reports Rabbi Meir’s willingness to waive his honor for peace, arguing from the divine name.
MODEL: Treat the argument as a downward comparison of claims of honor, conditional on the same purpose and a permission at the higher rank.
-/
namespace Talmud.PreacherReconciliation
open Catalog

def test (v : Person) (own divine : Nat) (peace permitted : Prop) := (v=«rebbi-zevadiah-the-son-in-law-of-rebbi-levi» ∧ own≤divine ∧ peace) ∨ (v=«rabbi-meir» ∧ (own≤divine ∧ peace → permitted))

theorem criterion (o d : Nat) (p q : Prop) (h : test «rebbi-zevadiah-the-son-in-law-of-rebbi-levi» o d p q) (k : test «rabbi-meir» o d p q) :
    q ∧ ¬(d<o) := by
  simp [test,«rebbi-zevadiah-the-son-in-law-of-rebbi-levi»,«rabbi-meir»] at * <;> grind

theorem boundary (o d : Nat) (p : Prop) :
    test «rabbi-meir» o d p False ↔ d<o ∨ ¬p := by
  simp [test,«rebbi-zevadiah-the-son-in-law-of-rebbi-levi»,«rabbi-meir»] at * <;> grind

end Talmud.PreacherReconciliation
