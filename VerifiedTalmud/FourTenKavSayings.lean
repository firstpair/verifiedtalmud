import VerifiedTalmud.Catalog
/-! 49b:10. This is a textual count of a rhetorical formula, without endorsing its stereotypes. Each of the four examples repeats ten and nine. Read kav as the common unit. In a ten-unit distribution the final explicit remainder of one uniquely fixes the first share. -/
namespace Talmud.FourTenKavSayings
open Catalog

def words : List String := ["עשרה", "קבים", "עזות", "ירדו", "לעולם", "תשעה", "נטלה", "מישן", "כו'", "עשרה", "קבים", "שיחה", "ירדו", "לעולם", "תשעה", "נטלו", "נשים", "כו'", "עשרה", "קבים", "שכרות", "ירדו", "לעולם", "תשעה", "נטלו", "כושים", "כו'", "עשרה", "קבים", "שינה", "ירדו", "לעולם", "תשעה", "נטלו", "עבדים", "ואחד", "נטלו", "כל", "העולם", "כולו"]

def remainder (n : Nat) := 10 - n
def count (word : String) := (words.filter (· == word)).length

theorem textualCase  :
    ((words.drop 0).take 3 = ["עשרה", "קבים", "עזות"] ∧
     (words.drop 9).take 3 = ["עשרה", "קבים", "שיחה"] ∧
     (words.drop 18).take 3 = ["עשרה", "קבים", "שכרות"] ∧
     (words.drop 27).take 3 = ["עשרה", "קבים", "שינה"]) ∧
    (count "עשרה" = 4 ∧ count "תשעה" = 4) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (n : Nat) :
    ((words.drop 35).take 5 = ["ואחד", "נטלו", "כל", "העולם", "כולו"]) ∧
    (remainder n = 1 ↔ n = 9) := by
  refine ⟨by decide, ?_⟩
  unfold remainder
  omega

end Talmud.FourTenKavSayings
