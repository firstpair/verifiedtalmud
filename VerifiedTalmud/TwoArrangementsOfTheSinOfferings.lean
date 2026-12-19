import VerifiedTalmud.Catalog
/-! 11a:3–4. For the Mishnah’s first three examples the disposition is fixed. For the remaining pair, being found before atonement allows grazing and replacement rather than being left to die. Encode the two questions in order, substitution and liability for misuse. For the alternatives in this Mishnah the same change in disposition changes both answers. -/
namespace Talmud.TwoArrangementsOfTheSinOfferings
open Catalog

def paragraph3 : List String := ["רישא", "פסיקא", "ליה", "סיפא", "לא", "פסיקא", "ליה"]
def paragraph4 : List String := ["הא", "תנא", "ליה", "גבי", "תמורה", "תנא", "התם", "משום", "תמורה", "תנא", "הכא", "משום", "מעילה"]

def words : List String := paragraph3 ++ paragraph4
def context11ap1 : List String := ["ואם", "עד", "שלא", "כיפרו", "הבעלים", "תרעה", "עד", "שתסתאב", "ותמכר", "ויקחו", "בדמיה", "אחרת", "ועושה", "תמורה", "ומועלין", "בה"]
def setAside (firstGroup atoned : Bool) := firstGroup || atoned
def topics (dies : Bool) := (!dies, !dies)

theorem textualCase (first : Bool) :
    ((words.drop 0).take 7 = ["רישא", "פסיקא", "ליה", "סיפא", "לא", "פסיקא", "ליה"]) ∧
    (((context11ap1.drop 0).take 8 = ["ואם", "עד", "שלא", "כיפרו", "הבעלים", "תרעה", "עד", "שתסתאב"] ∧ (context11ap1.drop 12).take 4 = ["ועושה", "תמורה", "ומועלין", "בה"]) ∧ (setAside first false ≠ setAside first true ↔ first = false)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases first <;> decide

theorem consequence (a : Bool) :
    ((words.drop 12).take 8 = ["תנא", "התם", "משום", "תמורה", "תנא", "הכא", "משום", "מעילה"]) ∧
    (((context11ap1.drop 0).take 8 = ["ואם", "עד", "שלא", "כיפרו", "הבעלים", "תרעה", "עד", "שתסתאב"] ∧ (context11ap1.drop 12).take 4 = ["ועושה", "תמורה", "ומועלין", "בה"]) ∧ ((topics (setAside false a)).1 = (topics (setAside false a)).2 ∧ topics (setAside false a) ≠ topics (setAside false (!a)))) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases a <;> decide

end Talmud.TwoArrangementsOfTheSinOfferings
