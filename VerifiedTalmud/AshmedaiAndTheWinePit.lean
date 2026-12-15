import VerifiedTalmud.Catalog
/-! 68a:11–12. He quoted the verses against wine and said he would not drink, but when thirsty he drank: only the first flag decides. The first flag marks that he woke and struggled, the second that his Master’s name is on the chain. With the name on it he may not tear it. -/
namespace Talmud.AshmedaiAndTheWinePit
open Catalog

def paragraph11 : List String := ["כי", "אתא", "סייריה", "לגושפנקא", "גלייה", "אשכחיה", "חמרא", "אמר", "כתיב", "(משלי", "כ,", "א)", "לץ", "היין", "הומה", "שכר", "וכל", "שוגה", "בו", "לא", "יחכם", "וכתיב", "(הושע", "ד,", "יא)", "זנות", "ויין", "ותירוש", "יקח", "לב", "לא", "אישתי", "כי", "צחי", "לא", "סגיא", "ליה", "אישתי", "רוה", "וגנא"]
def paragraph12 : List String := ["נחית", "אתא", "שדא", "ביה", "שושילתא", "סתמיה", "כי", "אתער", "הוה", "קא", "מיפרזל", "א\"ל", "שמא", "דמרך", "עלך", "שמא", "דמרך", "עלך"]

def words : List String := paragraph11 ++ paragraph12
abbrev drank (thirsty quotedVerses : Bool) : Bool := thirsty || (quotedVerses && false)
abbrev mayTear (awoke nameOnChain : Bool) : Bool := awoke && !nameOnChain

theorem textualCase (t v : Bool) :
    ((words.drop 30).take 8 = ["לא", "אישתי", "כי", "צחי", "לא", "סגיא", "ליה", "אישתי"]) ∧
    (drank t v = t) := by
  refine ⟨by decide, ?_⟩
  cases t <;> cases v <;> decide

theorem consequence (a n : Bool) :
    ((words.drop 52).take 6 = ["שמא", "דמרך", "עלך", "שמא", "דמרך", "עלך"]) ∧
    (mayTear a n = true ↔ a = true ∧ n = false) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases n <;> decide

end Talmud.AshmedaiAndTheWinePit
