import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Sotah 6:2:4. Rabbi Bun bar Hiyya asks what a later witness can change after the mother-in-law’s statement.
MODEL: Assume no drinking remains to decide. A single qualified monetary witness cannot remove the contract claim. Two only clear this numerical objection. Brackets supply part of the question.
-/
namespace Talmud.PriorRitualDisposition
open Catalog

def test (v : Person) (r : Prop) (n : Nat) := v=«rebbi-abun-b-rebbi-hiyya» ∧ ((¬r ∨ 2≤n))

theorem criterion (r : Prop) :
    test «rebbi-abun-b-rebbi-hiyya» r 1 ↔ test «rebbi-abun-b-rebbi-hiyya» r 0 ∧ ¬r := by
  simp [test] at * <;> grind

theorem boundary (r : Prop) (n : Nat) :
    test «rebbi-abun-b-rebbi-hiyya» r (n+1) ∧ ¬test «rebbi-abun-b-rebbi-hiyya» r n ↔ r ∧ n=1 := by
  simp [test] at * <;> grind

end Talmud.PriorRitualDisposition
