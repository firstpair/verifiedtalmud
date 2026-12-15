import VerifiedTalmud.Catalog
/-! 73b:1–4. Use the proposed classification of an ownerless Paschal offering as intrinsically deficient and the alternative timing defect as external. Fix the weekday case and compare only the two hypotheses tested in the argument. -/
namespace Talmud.ImmediateBurningAndTheNeedForRedesignation
open Catalog

def paragraph1 : List String := ["ותני", "עלה", "בחול", "כי", "האי", "גונא", "ישרף", "מיד", "אי", "אמרת", "בשלמא", "בעי", "עקירה", "האי", "פסח", "הוא", "וכיון", "דלית", "ליה", "בעלים", "הוה", "ליה", "פסולו", "בגופו", "אמטו", "להכי", "ישרף", "מיד"]
def paragraph2 : List String := ["אלא", "אי", "אמרת", "לא", "בעי", "עקירה", "מרישא", "הוה", "ליה", "שלמים", "פסולו", "משום", "מאי", "משום", "דבר", "אחר", "דקא", "שחיט", "ליה", "אחר", "תמיד", "של", "בין", "הערבים", "עיבור", "צורה", "בעי"]
def paragraph3 : List String := ["דתניא", "זה", "הכלל", "כל", "שפסולו", "בגופו", "ישרף", "מיד", "בדם", "ובבעלים", "תעובר", "צורתו", "ויצא", "לבית", "השריפה"]
def paragraph4 : List String := ["אלא", "לא", "תימא", "שחטו", "סתם", "כשר", "לשום", "עולה", "אלא", "אימא", "שחטו", "לשום", "עולה", "כשר", "אלמא", "בעי", "עקירה"]

def words : List String := paragraph1 ++ paragraph2 ++ paragraph3 ++ paragraph4
abbrev intrinsic (requiresChange noOwners : Bool) := requiresChange && noOwners
abbrev immediate (requiresChange noOwners : Bool) := intrinsic requiresChange noOwners

theorem textualCase (n : Bool) :
    ((words.drop 8).take 5 = ["אי", "אמרת", "בשלמא", "בעי", "עקירה"] ∧
     (words.drop 20).take 4 = ["הוה", "ליה", "פסולו", "בגופו"] ∧
     (words.drop 28).take 6 = ["אלא", "אי", "אמרת", "לא", "בעי", "עקירה"]) ∧
    (immediate true n ≠ immediate false n ↔ n = true) := by
  refine ⟨by decide, ?_⟩
  cases n <;> decide

theorem consequence (r : Bool) :
    ((words.drop 58).take 5 = ["כל", "שפסולו", "בגופו", "ישרף", "מיד"] ∧
     (words.drop 84).take 3 = ["אלמא", "בעי", "עקירה"]) ∧
    (immediate r true = true ↔ r = true) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

end Talmud.ImmediateBurningAndTheNeedForRedesignation
