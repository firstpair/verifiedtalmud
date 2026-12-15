import VerifiedTalmud.Catalog
/-! 116a:1. The first reading concerns presentation. The second concerns the household division of labor. Model his heating and her baking as separate requirements in the second interpretation. -/
namespace Talmud.TwoReadingsOfPovertyBread
open Catalog

def words : List String := ["אף", "כאן", "בפרוסה", "דבר", "אחר", "מה", "דרכו", "של", "עני", "הוא", "מסיק", "ואשתו", "אופה", "אף", "כאן", "נמי", "הוא", "מסיק", "ואשתו", "אופה"]

abbrev fits (process broken heats bakes : Bool) := if process then heats && bakes else broken

theorem textualCase (h b : Bool) :
    ((words.drop 0).take 5 = ["אף", "כאן", "בפרוסה", "דבר", "אחר"] ∧
     (words.drop 9).take 4 = ["הוא", "מסיק", "ואשתו", "אופה"]) ∧
    (fits false true h b = true ∧ fits true true h b = (h && b)) := by
  refine ⟨by decide, ?_⟩
  cases h <;> cases b <;> decide

theorem consequence (h b : Bool) :
    ((words.drop 13).take 7 = ["אף", "כאן", "נמי", "הוא", "מסיק", "ואשתו", "אופה"]) ∧
    (fits true false h b = true ↔ h = true ∧ b = true) := by
  refine ⟨by decide, ?_⟩
  cases h <;> cases b <;> decide

end Talmud.TwoReadingsOfPovertyBread
