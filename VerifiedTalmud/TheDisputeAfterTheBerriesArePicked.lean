import VerifiedTalmud.Catalog
/-! 33a:10. The argument brackets an independent obstacle in either of two ways. It requires no binding, or requires binding while declining the analogy with sukkah. Together these alternatives exclude exactly one combination. Within this proposed explanation of the dispute attributed to Rabbi Elazar ben Tzadok and the Sages, transferring the rule matters only if binding is required. The text does not distinguish the two namesakes in the index. -/
namespace Talmud.TheDisputeAfterTheBerriesArePicked
open Catalog

def words : List String := ["לימא", "כתנאי", "עבר", "ולקטן", "פסול", "דברי", "רבי", "אלעזר", "(בן)", "צדוק", "וחכמים", "מכשירין", "סברוה", "דכ\"ע", "לולב", "אין", "צריך", "אגד", "ואת\"ל", "צריך", "אגד", "לא", "ילפינן", "לולב", "מסוכה", "דכתיב", "בה", "תעשה", "ולא", "מן", "העשוי"]

def openIssue (bindNeed transfer : Bool) := !bindNeed || !transfer

theorem textualCase (b t : Bool) :
    ((words.drop 13).take 5 = ["דכ\"ע", "לולב", "אין", "צריך", "אגד"] ∧
     (words.drop 18).take 7 = ["ואת\"ל", "צריך", "אגד", "לא", "ילפינן", "לולב", "מסוכה"]) ∧
    (openIssue b t = true ↔ b = false ∨ (b = true ∧ t = false)) := by
  refine ⟨by decide, ?_⟩
  cases b <;> cases t <;> decide

theorem consequence (b : Bool) :
    ((words.drop 4).take 8 = ["פסול", "דברי", "רבי", "אלעזר", "(בן)", "צדוק", "וחכמים", "מכשירין"] ∧
     (words.drop 27).take 4 = ["תעשה", "ולא", "מן", "העשוי"]) ∧
    (openIssue b false ≠ openIssue b true ↔ b = true) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

end Talmud.TheDisputeAfterTheBerriesArePicked
