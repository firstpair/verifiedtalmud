import VerifiedTalmud.Catalog
/-! 83b:4. Limit the rule to actual service by a non-priest. The model represents the category of heavenly liability in the aligned account. Keep the baraita’s service condition when applying the quotation. The Hebrew gives Numbers 3:10 and the aligned edition cites the parallel in 18:7. No penalty for mere approach is inferred here. -/
namespace Talmud.TheOutsiderAndTempleService
open Catalog

def words : List String := ["וזר", "ששימש", "דכתיב", "(במדבר", "ג,", "י)", "והזר", "הקרב", "יומת:"]

abbrev case1332 (priest served : Bool) := priest = false ∧ served = true

theorem textualCase (s : Bool) :
    ((words.drop 0).take 2 = ["וזר", "ששימש"]) ∧
    (case1332 false s ↔ s = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (p : Bool) :
    ((words.drop 6).take 3 = ["והזר", "הקרב", "יומת:"]) ∧
    (¬ case1332 p false ∧ (case1332 p true ↔ p = false)) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

end Talmud.TheOutsiderAndTempleService
