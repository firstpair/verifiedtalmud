import VerifiedTalmud.Catalog

/-!
SOURCE: Bava Metzia 77a:14. The Gemara tests reconciling Rav’s rulings by distinguishing hired labor from a contract.
MODEL: Represent the proposed restriction of the stricter consequence to contracts. Let h and c indicate whether hired and contract cases respectively carry that consequence, and u an unrestricted reading. The paragraph begins an objection without completing it.
-/
namespace Talmud.WorkerWithdrawalDistinction
open Catalog

def test (v : Person) (h c u : Prop) := v=«rav» ∧ (¬h ∧ c ∧ (u → (h ↔ c)))

theorem criterion (h c : Prop) :
    test «rav» h c False ∧ ¬test «rav» h c True ↔ ¬h ∧ c := by
  simp [test] at * <;> grind

theorem boundary (h c u : Prop) (q : test «rav» h c u) :
    ¬u ∧ ¬test «rav» c h u ∧ ¬test «rav» h h u := by
  simp [test] at * <;> grind

end Talmud.WorkerWithdrawalDistinction
