import VerifiedTalmud.Catalog
/-! 59a:11–12. Treat the decree as an additional ground of restriction. An exception qualifies only that ground. The reconciliation distinguishes the purpose of enactment from the application of its own exceptions. -/
namespace Talmud.TheStainDecreeAndItsApplication
open Catalog

def paragraph11 : List String := ["מעשה", "באשה", "[וכו']", "והתניא", "לא", "אמרו", "חכמים", "את", "הדבר", "להקל", "אלא", "להחמיר"]
def paragraph12 : List String := ["אמר", "רבינא", "לא", "להקל", "על", "דברי", "תורה", "אלא", "להחמיר", "על", "דברי", "תורה", "וכתמים", "עצמן", "דרבנן"]

def words : List String := paragraph11 ++ paragraph12
abbrev restricted (torah stain exceptionApplies : Bool) := torah || (stain && !exceptionApplies)

theorem textualCase (s e : Bool) :
    ((words.drop 4).take 8 = ["לא", "אמרו", "חכמים", "את", "הדבר", "להקל", "אלא", "להחמיר"]) ∧
    (restricted true s e = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> cases e <;> decide

theorem consequence (t s : Bool) :
    ((words.drop 14).take 13 = ["לא", "להקל", "על", "דברי", "תורה", "אלא", "להחמיר", "על", "דברי", "תורה", "וכתמים", "עצמן", "דרבנן"]) ∧
    (restricted t s false ≠ restricted t s true ↔ t = false ∧ s = true) := by
  refine ⟨by decide, ?_⟩
  cases t <;> cases s <;> decide

end Talmud.TheStainDecreeAndItsApplication
