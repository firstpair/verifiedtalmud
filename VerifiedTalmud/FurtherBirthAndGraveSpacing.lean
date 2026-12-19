import VerifiedTalmud.Catalog
/-! 64b:7, 64b:11–12. Test the rejected inference when a further miscarriage is beyond the original period but still during the period counted from the intervening miscarriage. Model the day of completion as inclusive. For previously unknown bodies lying normally, model only the one, two and three body cases. Test the inclusive bounds on the span of a row of three, in cubits. -/
namespace Talmud.FurtherBirthAndGraveSpacing
open Catalog

def paragraph7 : List String := ["יכול", "לא", "תביא", "על", "לידה", "שלפני", "מלאת", "אבל", "תביא", "על", "לידה", "שלאחר", "מלאת", "ותיפטר", "משתיהן"]
def paragraph11 : List String := ["מתני׳", "המוצא", "מת", "בתחילה", "מושכב", "כדרכו", "נוטלו", "ואת", "תפוסתו"]
def paragraph12 : List String := ["שנים", "נוטלן", "ואת", "תפוסתן", "מצא", "שלשה", "אם", "יש", "בין", "זה", "לזה", "מד'", "אמות", "ועד", "שמונה", "הרי", "זו", "שכונת", "קברות"]

def words : List String := paragraph7 ++ paragraph11 ++ paragraph12
def context64bp8 : List String := ["ת\"ל", "(ויקרא", "יב,", "ו)", "ובמלאת", "ימי", "טהרה", "ביום", "מלאת", "תביא", "תוך", "מלאת", "לא", "תביא"]
def due (boundary day : Nat) := decide (boundary ≤ day)
def cemetery (count span : Nat) := decide (3 ≤ count ∧ 4 ≤ span ∧ span ≤ 8)

theorem shiftedBoundary (a b d : Nat) :
    ((words.drop 7).take 6 = ["אבל", "תביא", "על", "לידה", "שלאחר", "מלאת"]) ∧
    (((context64bp8.drop 7).take 7 = ["ביום", "מלאת", "תביא", "תוך", "מלאת", "לא", "תביא"]) ∧ (a ≤ d → d < b → due a d = true ∧ due b d = false)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  simp [due]
  omega

theorem measuredRow (n s : Nat) :
    ((words.drop 21).take 3 = ["נוטלו", "ואת", "תפוסתו"] ∧
     (words.drop 35).take 4 = ["מד'", "אמות", "ועד", "שמונה"]) ∧
    (n ≤ 3 → (cemetery n s = true ↔ n = 3 ∧ 4 ≤ s ∧ s ≤ 8)) := by
  refine ⟨by decide, ?_⟩
  simp [cemetery]
  omega

end Talmud.FurtherBirthAndGraveSpacing
