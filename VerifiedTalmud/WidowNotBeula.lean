import VerifiedTalmud.Catalog
/-! 59a:14. Unnatural. Yes, not beula. -/
namespace Talmud.WidowNotBeula
open Catalog

def words : List String := ["היכי", "דמי", "אלימא", "בכדרכה", "מאי", "איריא", "משום", "אלמנה", "תיפוק", "ליה", "משום", "דהויא", "לה", "בעולה", "אלא", "לאו", "שלא", "כדרכה", "ומשום", "אלמנה", "אין", "משום", "בעולה", "לא"]

abbrev widow4752 : Bool := true

theorem textualCase  :
    ((words.drop 14).take 4 = ["אלא", "לאו", "שלא", "כדרכה"]) ∧
    (widow4752 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 18).take 6 = ["ומשום", "אלמנה", "אין", "משום", "בעולה", "לא"]) ∧
    (widow4752 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.WidowNotBeula
