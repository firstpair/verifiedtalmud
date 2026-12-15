import VerifiedTalmud.Catalog
/-! 9a:9. Model Rabban Gamliel’s personal deadline separately from the deadline he attributes to others. The question assumes he rejects midnight for himself. Assume the formula occurs and that Rabban Gamliel rejects the deadline. Test the inference from that formula to personal endorsement. -/
namespace Talmud.WhoseMidnightLimitIsImplied
open Catalog

def words : List String := ["ור\"ג", "מי", "קאמר", "עד", "חצות", "דקתני", "ולא", "זו", "בלבד", "אמרו"]

abbrev apparent (impliesEndorsement endorses : Prop) := impliesEndorsement → endorses

def inPassage (p : Person) : Bool :=
  if p = «rabban-gamliel» then decide ((words.drop 0).take 1 = ["ור\"ג"]) else
  false

theorem textualCase (reported personal : Bool) (quoted : reported = true) (rejects : personal = false) :
    (inPassage «rabban-gamliel» = true ∧
     (words.drop 0).take 5 = ["ור\"ג", "מי", "קאמר", "עד", "חצות"]) ∧
    (reported ≠ personal) := by
  refine ⟨by decide, ?_⟩
  simp [quoted, rejects]

theorem consequence (formula endorses : Prop) (said : formula) (rejects : ¬ endorses) :
    (inPassage «rabban-gamliel» = true ∧
     (words.drop 5).take 5 = ["דקתני", "ולא", "זו", "בלבד", "אמרו"]) ∧
    (¬ apparent formula endorses) := by
  refine ⟨by decide, ?_⟩
  exact fun h => rejects (h said)

end Talmud.WhoseMidnightLimitIsImplied
