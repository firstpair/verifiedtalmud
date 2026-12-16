import VerifiedTalmud.Catalog
/-! 94a:12. Continue the explanation on 94b. Hold all other conditions fixed. The sister’s union cannot take effect during the first wife’s lifetime despite the report. Test only a barrier arising from a legally effective second marriage. The continuation explains why the invalid attempt creates none. -/
namespace Talmud.TheErroneousReportAndTheSister
open Catalog

def words : List String := ["מתני׳", "מי", "שהלכה", "אשתו", "למדה\"י", "באו", "ואמרו", "לו", "מתה", "אשתך", "ונשא", "את", "אחותה", "ואח\"כ", "באת", "אשתו", "מותרת", "לחזור"]

abbrev second324 (alive attempted : Bool) := !alive && attempted
abbrev barrier324 (alive attempted : Bool) := alive && second324 alive attempted

theorem textualCase (a : Bool) :
    ((words.drop 5).take 8 = ["באו", "ואמרו", "לו", "מתה", "אשתך", "ונשא", "את", "אחותה"] ∧
     (words.drop 14).take 2 = ["באת", "אשתו"]) ∧
    (second324 a true = true ↔ a = false) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

theorem consequence (t : Bool) :
    ((words.drop 13).take 5 = ["ואח\"כ", "באת", "אשתו", "מותרת", "לחזור"]) ∧
    (barrier324 true t = false ∧ second324 true t = false) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

end Talmud.TheErroneousReportAndTheSister
