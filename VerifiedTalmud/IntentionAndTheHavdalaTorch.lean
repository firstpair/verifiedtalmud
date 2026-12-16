import VerifiedTalmud.Catalog
/-! 103b:5–6. In the proposed comparison an interruption requires withdrawing the intention to drink. Grace has that premise while kiddush and havdala lack it. Distinguish availability of light from the preferred form for havdala. The existing candle supplies the first, the torch adds the second. -/
namespace Talmud.IntentionAndTheHavdalaTorch
open Catalog

def paragraph5 : List String := ["ולא", "היא", "התם", "עקר", "דעתיה", "ממשתיא", "הכא", "לא", "עקר", "דעתיה", "ממשתיא"]
def paragraph6 : List String := ["כי", "מטא", "לאבדולי", "קם", "שמעיה", "ואדליק", "אבוקה", "משרגא", "א\"ל", "למה", "לך", "כולי", "האי", "הא", "מנחא", "שרגא", "א\"ל", "שמעא", "מדעתיה", "דנפשיה", "קא", "עביד", "א\"ל", "אי", "לא", "שמיע", "ליה", "מיניה", "דמר", "לא", "הוה", "עביד", "א\"ל", "לא", "סבר", "ליה", "מר", "אבוקה", "להבדלה", "מצוה", "מן", "המובחר"]

def words : List String := paragraph5 ++ paragraph6
abbrev covers207 (prior withdrawn : Bool) := prior && !withdrawn
abbrev light207 (candle torch : Bool) := (candle || torch, torch)

theorem textualCase (b : Bool) :
    ((words.drop 2).take 9 = ["התם", "עקר", "דעתיה", "ממשתיא", "הכא", "לא", "עקר", "דעתיה", "ממשתיא"]) ∧
    (covers207 b true = false ∧ covers207 b false = b) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

theorem consequence (t : Bool) :
    ((words.drop 24).take 3 = ["הא", "מנחא", "שרגא"] ∧
     (words.drop 48).take 5 = ["אבוקה", "להבדלה", "מצוה", "מן", "המובחר"]) ∧
    (light207 true t = (true,t)) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

end Talmud.IntentionAndTheHavdalaTorch
