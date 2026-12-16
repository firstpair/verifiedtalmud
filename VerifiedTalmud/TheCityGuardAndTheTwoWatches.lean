import VerifiedTalmud.Catalog
/-! 26a:4. The pair records the sukka obligation by day and by night. For a guard assigned just one period the obligation applies in the other period. Restrict attention to this duty-based exemption. Covering both periods yields the third case and is the only assignment that removes both obligations on this ground. -/
namespace Talmud.TheCityGuardAndTheTwoWatches
open Catalog

def words : List String := ["ת\"ר", "שומרי", "העיר", "ביום", "פטורין", "מן", "הסוכה", "ביום", "וחייבין", "בלילה", "שומרי", "העיר", "בלילה", "פטורין", "מן", "הסוכה", "בלילה", "וחייבין", "ביום", "שומרי", "העיר", "בין", "ביום", "ובין", "בלילה", "פטורים", "מן", "הסוכה", "בין", "ביום", "ובין", "בלילה"]

abbrev duty910 (day night : Bool) := (!day,!night)

theorem textualCase  :
    ((words.drop 1).take 9 = ["שומרי", "העיר", "ביום", "פטורין", "מן", "הסוכה", "ביום", "וחייבין", "בלילה"] ∧
     (words.drop 10).take 9 = ["שומרי", "העיר", "בלילה", "פטורין", "מן", "הסוכה", "בלילה", "וחייבין", "ביום"]) ∧
    (duty910 true false = (false,true) ∧ duty910 false true = (true,false)) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (d n : Bool) :
    ((words.drop 19).take 13 = ["שומרי", "העיר", "בין", "ביום", "ובין", "בלילה", "פטורים", "מן", "הסוכה", "בין", "ביום", "ובין", "בלילה"]) ∧
    (duty910 d n = (false,false) ↔ d = true ∧ n = true) := by
  refine ⟨by decide, ?_⟩
  cases d <;> cases n <;> decide

end Talmud.TheCityGuardAndTheTwoWatches
