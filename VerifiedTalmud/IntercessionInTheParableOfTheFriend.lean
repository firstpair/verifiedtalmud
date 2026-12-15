import VerifiedTalmud.Catalog
/-! 32a:15. In the parable take fear as the initial obstacle and recognition as sufficient to remove it. Model the friend’s intervention only, holding his initial fear fixed. -/
namespace Talmud.IntercessionInTheParableOfTheFriend
open Catalog

def words : List String := ["משל", "למלך", "שכעס", "על", "בנו", "והיה", "מכהו", "מכה", "גדולה", "והיה", "אוהבו", "יושב", "לפניו", "ומתירא", "לומר", "לו", "דבר", "אמר", "המלך", "אלמלא", "אוהבי", "זה", "שיושב", "לפני", "הרגתיך", "אמר", "דבר", "זה", "תלוי", "בי", "מיד", "עמד", "והצילו:"]

abbrev acts (afraid recognizesRole : Bool) := !afraid || recognizesRole
abbrev rescues (present afraid recognizesRole : Bool) := present && acts afraid recognizesRole

theorem textualCase (f : Bool) :
    ((words.drop 9).take 8 = ["והיה", "אוהבו", "יושב", "לפניו", "ומתירא", "לומר", "לו", "דבר"] ∧
     (words.drop 26).take 4 = ["דבר", "זה", "תלוי", "בי"]) ∧
    (acts f false ≠ acts f true ↔ f = true) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

theorem consequence (p : Bool) :
    ((words.drop 19).take 5 = ["אלמלא", "אוהבי", "זה", "שיושב", "לפני"] ∧
     (words.drop 30).take 3 = ["מיד", "עמד", "והצילו:"]) ∧
    (rescues p true true = p ∧ rescues p true false = false) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

end Talmud.IntercessionInTheParableOfTheFriend
