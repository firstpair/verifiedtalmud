import VerifiedTalmud.Catalog

/-!
SOURCE: Bava Kamma 55a:12. Rabbi Yirmeya transmits Reish Lakish’s rule for distinct marine kinds.
MODEL: Use kind labels as natural numbers. All pairs in the comparison are marine and other elements are fixed. Only the diverse-kind element of the analogy is formalized.
-/
namespace Talmud.MarineKindsTransfer
open Catalog

def test (v w : Person) (a b : Nat) := v=«rabbi-yirmeyah» ∧ w=«rabbi-shimon-b-lakish» ∧ (a≠b)

theorem criterion (a b c : Nat) (h : test «rabbi-yirmeyah» «rabbi-shimon-b-lakish» a b) :
    test «rabbi-yirmeyah» «rabbi-shimon-b-lakish» a c ∨ test «rabbi-yirmeyah» «rabbi-shimon-b-lakish» c b := by
  simp [test,«rabbi-yirmeyah»,«rabbi-shimon-b-lakish»] at * <;> grind

theorem boundary (a b c : Nat) (h : test «rabbi-yirmeyah» «rabbi-shimon-b-lakish» a b) (q : ¬test «rabbi-yirmeyah» «rabbi-shimon-b-lakish» b c) :
    test «rabbi-yirmeyah» «rabbi-shimon-b-lakish» a c ∧ ¬test «rabbi-yirmeyah» «rabbi-shimon-b-lakish» c b := by
  simp [test,«rabbi-yirmeyah»,«rabbi-shimon-b-lakish»] at * <;> grind

end Talmud.MarineKindsTransfer
