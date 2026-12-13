import VerifiedTalmud.Catalog

/-!
SOURCE: Makkot 16b:12. Rabbi Yohanan’s two crushed ants and one whole and Rav Yosef’s one crushed and one whole are reconciled by size.
MODEL: For a common positive olive-bulk threshold k use integral units and equal individual sizes within each sample only. Model sufficient total bulk, without assuming minimal counts or modeling penalties.
-/
namespace Talmud.OliveBulkSizeReconciliation
open Catalog

def test (v : Person) (s k : Nat) := 0<k ∧ (v=«rabbi-yochanan-b-napacha» ∧ k≤3*s ∨ v=«rav-yosef-b-chiyya» ∧ k≤2*s)

theorem criterion (s k : Nat) :
    test «rabbi-yochanan-b-napacha» s k ∧ ¬test «rav-yosef-b-chiyya» s k ↔ 2*s<k ∧ k≤3*s := by
  simp [test,«rabbi-yochanan-b-napacha»,«rav-yosef-b-chiyya»] at * <;> grind

theorem boundary (s t k : Nat) (h : test «rabbi-yochanan-b-napacha» s k) (q : ¬test «rav-yosef-b-chiyya» s k) (r : test «rav-yosef-b-chiyya» t k) :
    s<t ∧ k-2*s≤2*(t-s) := by
  simp [test,«rabbi-yochanan-b-napacha»,«rav-yosef-b-chiyya»] at * <;> grind

end Talmud.OliveBulkSizeReconciliation
