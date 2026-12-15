import VerifiedTalmud.Catalog
import VerifiedTalmud.YehoshuaBenLeviOnTheLowlyInSpirit
/-! 43b:2. Use true for a meal offering and false for a burnt offering. Consider only the credit attributed to the act itself. Test both examples within the wider statement about humility. Credit is figurative and does not discharge ritual obligations. -/
namespace Talmud.HumbleSpiritAndOfferingCredit
open Catalog

def words : List String := ["ואריב\"ל", "בזמן", "שבית", "המקדש", "קיים", "אדם", "מקריב", "עולה", "שכר", "עולה", "בידו", "מנחה", "שכר", "מנחה", "בידו", "אבל", "מי", "שדעתו", "שפלה", "מעלה", "עליו", "הכתוב", "כאילו", "הקריב", "כל", "הקרבנות", "כולן", "שנאמר", "(תהלים", "נא,", "יט)", "זבחי", "אלהים", "רוח", "נשברה", "ולא", "עוד", "אלא", "שאין", "תפלתו", "נמאסת", "שנאמר", "(תהלים", "נא,", "יט)", "לב", "נשבר", "ונדכה", "אלהים", "לא", "תבזה:"]

abbrev credit (humble mealRequested mealBrought : Bool) := humble || (mealRequested == mealBrought)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehoshua-b-levi» then decide ((words.drop 0).take 1 = ["ואריב\"ל"]) else
  false

abbrev parallelWords := (words.drop 2).take 24

theorem textualCase (q b : Bool) :
    (inPassage «rabbi-yehoshua-b-levi» = true ∧
     (words.drop 5).take 10 = ["אדם", "מקריב", "עולה", "שכר", "עולה", "בידו", "מנחה", "שכר", "מנחה", "בידו"] ∧
     parallelWords = ((Talmud.YehoshuaBenLeviOnTheLowlyInSpirit.paragraph2).drop 13).take 24) ∧
    (credit false q b = true ↔ q = b) := by
  refine ⟨by decide, ?_⟩
  cases q <;> cases b <;> decide

theorem consequence (h b : Bool) :
    (inPassage «rabbi-yehoshua-b-levi» = true ∧
     (words.drop 15).take 12 = ["אבל", "מי", "שדעתו", "שפלה", "מעלה", "עליו", "הכתוב", "כאילו", "הקריב", "כל", "הקרבנות", "כולן"]) ∧
    ((credit h true b && credit h false b) = true ↔ h = true) := by
  refine ⟨by decide, ?_⟩
  cases h <;> cases b <;> decide

end Talmud.HumbleSpiritAndOfferingCredit
