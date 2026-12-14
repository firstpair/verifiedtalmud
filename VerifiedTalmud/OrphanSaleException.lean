import VerifiedTalmud.Catalog

/-!
SOURCE: Bekhorot 32a:1-3. Rav Shmuel bar Yitzhak supports Rava’s account of an ordinary sale of animal tithe for orphans.
MODEL: Within the blemished animal case distinguish ordinary sale after slaughter from the route through inclusion with an unappraised item. The result combines the named position with the preceding exception.
-/
namespace Talmud.OrphanSaleException
open Catalog

def test (v w : Person) (s o i : Prop) := v=«rava» ∧ w=«rabbi-shmuel-b-yitzhak» ∧ (s ∧ (o ∨ i))

theorem criterion (s o i : Prop) :
    test «rava» «rabbi-shmuel-b-yitzhak» s o i ∧ ¬test «rava» «rabbi-shmuel-b-yitzhak» s False i ↔ s ∧ o ∧ ¬i := by
  simp [test,«rava»,«rabbi-shmuel-b-yitzhak»] at * <;> grind

theorem boundary (s o i : Prop) :
    test «rava» «rabbi-shmuel-b-yitzhak» s o False ∧ test «rava» «rabbi-shmuel-b-yitzhak» s False i ↔ s ∧ o ∧ i := by
  simp [test,«rava»,«rabbi-shmuel-b-yitzhak»] at * <;> grind

end Talmud.OrphanSaleException
