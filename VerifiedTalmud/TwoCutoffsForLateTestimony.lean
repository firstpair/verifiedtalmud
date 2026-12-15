import VerifiedTalmud.Catalog
/-! 31b:6. Model the first reading as closing argument when claims are exhausted. Assume the later summons has not occurred. Under the stated reading of Rabban Shimon ben Gamliel later solicitation is decisive. Assume it follows exhaustion of the claims. -/
namespace Talmud.TwoCutoffsForLateTestimony
open Catalog

def words : List String := ["הא", "גופא", "קשיא", "אמרת", "יסתתם", "טענותיו", "אתאן", "לרבנן", "והדר", "אמרת", "קרבו", "איש", "פלוני", "ופלוני", "והעידוני", "אתאן", "לרשב\"ג"]

abbrev rejected (rabbis stopped summoned : Bool) := if rabbis then stopped else summoned

def inPassage (p : Person) : Bool :=
  if p = «rabban-shimon-b-gamliel-(ii)» then decide ((words.drop 16).take 1 = ["לרשב\"ג"]) else
  false

theorem textualCase (r : Bool) :
    (inPassage «rabban-shimon-b-gamliel-(ii)» = true ∧
     (words.drop 3).take 5 = ["אמרת", "יסתתם", "טענותיו", "אתאן", "לרבנן"]) ∧
    (rejected r true false = true ↔ r = true) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

theorem consequence (c s : Bool) :
    (inPassage «rabban-shimon-b-gamliel-(ii)» = true ∧
     (words.drop 10).take 7 = ["קרבו", "איש", "פלוני", "ופלוני", "והעידוני", "אתאן", "לרשב\"ג"]) ∧
    ((s = true → c = true) → (rejected true c s ≠ rejected false c s ↔ c = true ∧ s = false)) := by
  refine ⟨by decide, ?_⟩
  cases c <;> cases s <;> decide

end Talmud.TwoCutoffsForLateTestimony
