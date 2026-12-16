import VerifiedTalmud.Catalog
/-! 14b:1. The answer to the difficulty on 14a distinguishes trustworthiness in Torah from commercial honesty in Jerusalem. Of the two domains the affirmative statement applies only to Torah. -/
namespace Talmud.TrustInStudyAndTrade
open Catalog

def words : List String := ["הא", "בדברי", "תורה", "הא", "במשא", "ומתן", "בדברי", "תורה", "הוו", "במשא", "ומתן", "לא", "הוו."]

abbrev trusted565 (torah : Bool) := torah

theorem textualCase  :
    ((words.drop 0).take 6 = ["הא", "בדברי", "תורה", "הא", "במשא", "ומתן"]) ∧
    (trusted565 true ≠ trusted565 false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (t : Bool) :
    ((words.drop 6).take 7 = ["בדברי", "תורה", "הוו", "במשא", "ומתן", "לא", "הוו."]) ∧
    (trusted565 t = true ↔ t = true) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

end Talmud.TrustInStudyAndTrade
