import VerifiedTalmud.Catalog
/-! 20b:8. The examples are alternatives evaluated against the facts. Exactly one declaration is false for any fixed history. Compare the proposed inclusion of past assertions with the future-only account. This records the objection without adopting its interpretation of the baraita. -/
namespace Talmud.TheObjectionFromPastOaths
open Catalog

def words : List String := ["מיתיבי", "שוא", "ושקר", "אחד", "הן", "מאי", "לאו", "מדשוא", "לשעבר", "אף", "שקר", "נמי", "לשעבר", "אלמא", "אכלתי", "ולא", "אכלתי", "שקר", "הוא"]

abbrev false269 (asserted ate : Bool) := asserted != ate
abbrev scope269 (pastAllowed past : Bool) := pastAllowed || !past

theorem textualCase (a : Bool) :
    ((words.drop 14).take 5 = ["אכלתי", "ולא", "אכלתי", "שקר", "הוא"]) ∧
    (false269 true a ≠ false269 false a) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

theorem consequence (p : Bool) :
    ((words.drop 5).take 8 = ["מאי", "לאו", "מדשוא", "לשעבר", "אף", "שקר", "נמי", "לשעבר"]) ∧
    (scope269 true p ≠ scope269 false p ↔ p = true) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

end Talmud.TheObjectionFromPastOaths
