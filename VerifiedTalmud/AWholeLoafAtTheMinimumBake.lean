import VerifiedTalmud.Catalog
/-! 37a:18. The quotation continues on 37b. The requirement of one whole loaf might have suggested excluding even intact partially baked loaves that pass the no-strands test. Rava’s extension accepts sufficient partial baking without allowing a broken piece as the priestly portion. -/
namespace Talmud.AWholeLoafAtTheMinimumBake
open Catalog

def words : List String := ["מהו", "דתימא", "הואיל", "וכתיב", "(ויקרא", "ז,", "יב)", "והקריב", "ממנו"]

abbrev qualifies777 (intact noStrands fullyBaked : Bool) := intact && (noStrands || fullyBaked)

theorem textualCase (i n : Bool) :
    ((words.drop 0).take 9 = ["מהו", "דתימא", "הואיל", "וכתיב", "(ויקרא", "ז,", "יב)", "והקריב", "ממנו"]) ∧
    (qualifies777 i n false = true ↔ i = true ∧ n = true) := by
  refine ⟨by decide, ?_⟩
  cases i <;> cases n <;> decide

theorem consequence (n f : Bool) :
    ((words.drop 7).take 2 = ["והקריב", "ממנו"]) ∧
    (qualifies777 false n f = false) := by
  refine ⟨by decide, ?_⟩
  cases n <;> cases f <;> decide

end Talmud.AWholeLoafAtTheMinimumBake
