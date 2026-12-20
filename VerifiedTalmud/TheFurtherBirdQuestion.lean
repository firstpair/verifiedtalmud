import VerifiedTalmud.Catalog
/-! 63a:5. The question compares two classes of carcasses with respect to impurity of clothing upon swallowing. Use the distinction proposed in the text for this specific double-payment analogy. On this answer the inclusive word admits both classes of birds. Limit the rule to this passage since the next question raises the distinct wording about tithes. -/
namespace Talmud.TheFurtherBirdQuestion
open Catalog

def words : List String := ["ואימא", "לאתויי", "עופות", "טהורים", "דומיא", "דשה", "דמטמא", "בגדים", "אבית", "הבליעה", "אבל", "עופות", "טמאים", "דלית", "בהו", "טומאה", "דלא", "מטמאי", "בגדים", "אבית", "הבליעה", "לא", "כל", "ריבויא", "הוא"]
def context63ap4 : List String := ["אמרי", "א\"כ", "נכתוב", "רחמנא", "שור", "וחמור", "שה", "למה", "לי", "ש\"מ", "לאתויי", "עופות"]
def context63ap6 : List String := ["וכל", "היכא", "דכתב", "כל", "ריבויא", "הוא", "והא", "גבי", "מעשר", "דכתיב", "כל", "וקא", "דרשינן", "ליה", "בכלל", "ופרט"]


def includesBird (inclusive impartsImpurity : Bool) := inclusive || impartsImpurity

theorem narrow (transmits : Bool) :
    ((context63ap4.drop 6).take 6 = ["שה", "למה", "לי", "ש\"מ", "לאתויי", "עופות"] ∧
     (words.drop 1).take 5 = ["לאתויי", "עופות", "טהורים", "דומיא", "דשה"] ∧
     (words.drop 10).take 6 = ["אבל", "עופות", "טמאים", "דלית", "בהו", "טומאה"]) ∧
    ((includesBird false transmits = true ↔ transmits = true) ∧ includesBird false false = false) := by
  refine ⟨by decide, ?_⟩
  cases transmits <;> decide

theorem answer (transmits : Bool) :
    ((context63ap4.drop 6).take 6 = ["שה", "למה", "לי", "ש\"מ", "לאתויי", "עופות"] ∧
     (context63ap6.drop 6).take 5 = ["והא", "גבי", "מעשר", "דכתיב", "כל"] ∧
     (words.drop 22).take 3 = ["כל", "ריבויא", "הוא"]) ∧
    (includesBird true transmits = true ∧ (includesBird true transmits ≠ includesBird false transmits ↔ transmits = false)) := by
  refine ⟨by decide, ?_⟩
  cases transmits <;> decide

end Talmud.TheFurtherBirdQuestion
