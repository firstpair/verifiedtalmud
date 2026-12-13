import VerifiedTalmud.Catalog
/-! 98a:17. Under a material reading of the condition supplied by Elijah, nonarrival is compatible with the promise exactly when the condition is unmet. The unconditional expectation fails while the conditional reading survives precisely in the case of neither listening nor arrival. -/
namespace Talmud.TodayIfYouListen
open Catalog

def words : List String := ["אזל", "לגביה", "אמר", "ליה", "שלום", "עליך", "רבי", "ומורי", "אמר", "ליה", "שלום", "עליך", "בר", "ליואי", "א\"ל", "לאימת", "אתי", "מר", "א\"ל", "היום", "אתא", "לגבי", "אליהו", "א\"ל", "מאי", "אמר", "לך", "א\"ל", "שלום", "עליך", "בר", "ליואי", "א\"ל", "אבטחך", "לך", "ולאבוך", "לעלמא", "דאתי", "א\"ל", "שקורי", "קא", "שקר", "בי", "דאמר", "לי", "היום", "אתינא", "ולא", "אתא", "א\"ל", "הכי", "אמר", "לך", "(תהלים", "צה,", "ז)", "היום", "אם", "בקולו", "תשמעו"]

def conditionalPromise (listens arrives : Bool) := listens = true → arrives = true

def inPassage (p : Person) : Bool :=
  if p = «elijah» then decide ((words.drop 22).take 1 = ["אליהו"]) else
  false

theorem textualCase (l : Bool) :
    (inPassage «elijah» = true ∧
     (words.drop 43).take 6 = ["דאמר", "לי", "היום", "אתינא", "ולא", "אתא"] ∧
     (words.drop 56).take 4 = ["היום", "אם", "בקולו", "תשמעו"]) ∧
    (conditionalPromise l false ↔ l = false) := by
  refine ⟨by decide, ?_⟩
  cases l <;> simp [conditionalPromise]

theorem consequence (l a : Bool) :
    (inPassage «elijah» = true ∧
     (words.drop 15).take 5 = ["לאימת", "אתי", "מר", "א\"ל", "היום"] ∧
     (words.drop 49).take 4 = ["א\"ל", "הכי", "אמר", "לך"] ∧
     (words.drop 56).take 4 = ["היום", "אם", "בקולו", "תשמעו"]) ∧
    ((conditionalPromise l a ∧ a ≠ true) ↔ l = false ∧ a = false) := by
  refine ⟨by decide, ?_⟩
  cases l <;> cases a <;> simp [conditionalPromise]

end Talmud.TodayIfYouListen
