import VerifiedTalmud.Catalog
/-! 57a:4. Partners coded 1 mother, 2 betrothed girl, 3 sister; signs coded 10 understanding, 20 Torah, 30 wisdom. The sister is wisdom, from “Say unto wisdom: You are my sister”; each union points to a different sign. -/
namespace Talmud.DreamsOfForbiddenUnions
open Catalog

def words : List String := ["הבא", "על", "אמו", "בחלום", "יצפה", "לבינה", "שנאמר", "(משלי", "ב,", "ג)", "כי", "אם", "לבינה", "תקרא", "הבא", "על", "נערה", "מאורסה", "יצפה", "לתורה", "שנאמר", "(דברים", "לג,", "ד)", "תורה", "צוה", "לנו", "משה", "מורשה", "קהלת", "יעקב", "אל", "תקרי", "מורשה", "אלא", "מאורשה", "הבא", "על", "אחותו", "בחלום", "יצפה", "לחכמה", "שנאמר", "(משלי", "ז,", "ד)", "אמור", "לחכמה", "אחותי", "את", "הבא", "על", "אשת", "איש", "בחלום", "מובטח", "לו", "שהוא", "בן", "העולם", "הבא", "וה\"מ", "דלא", "ידע", "לה", "ולא", "הרהר", "בה", "מאורתא"]

abbrev dreamSign (partner : Nat) : Nat := if partner = 1 then 10 else if partner = 2 then 20 else if partner = 3 then 30 else 0

theorem textualCase  :
    ((words.drop 0).take 6 = ["הבא", "על", "אמו", "בחלום", "יצפה", "לבינה"]) ∧
    (dreamSign 1 = 10 ∧ dreamSign 2 = 20) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 36).take 6 = ["הבא", "על", "אחותו", "בחלום", "יצפה", "לחכמה"]) ∧
    (dreamSign 3 = 30 ∧ dreamSign 1 ≠ dreamSign 3) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.DreamsOfForbiddenUnions
