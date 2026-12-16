import VerifiedTalmud.Catalog
/-! 19a:17. The reply makes statute decisive even where law is written. Compare the initial conjunctive reading for that setting. The two tests diverge on statute alone. This locates the distinction raised by the surrounding discussion. -/
namespace Talmud.StatuteDespiteThePresenceOfLaw
open Catalog

def words : List String := ["והא", "תורה", "וחוקה", "קא", "אמר", "ה\"ק", "אף", "על", "גב", "דכתיב", "תורה", "אי", "כתיבא", "חוקה", "אין", "ואי", "לא", "לא"]

abbrev both113 (law statute : Bool) := law && statute
abbrev decisive113 (statute : Bool) := statute

theorem textualCase (s : Bool) :
    ((words.drop 6).take 12 = ["אף", "על", "גב", "דכתיב", "תורה", "אי", "כתיבא", "חוקה", "אין", "ואי", "לא", "לא"]) ∧
    (both113 true s = decisive113 s ∧ (decisive113 s = true ↔ s = true)) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (l s : Bool) :
    ((words.drop 0).take 5 = ["והא", "תורה", "וחוקה", "קא", "אמר"] ∧
     (words.drop 11).take 4 = ["אי", "כתיבא", "חוקה", "אין"]) ∧
    (both113 l s ≠ decisive113 s ↔ l = false ∧ s = true) := by
  refine ⟨by decide, ?_⟩
  cases l <;> cases s <;> decide

end Talmud.StatuteDespiteThePresenceOfLaw
