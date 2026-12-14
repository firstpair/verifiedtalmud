import VerifiedTalmud.Catalog
/-! 12b:6–8. Twelve months from day to day; “for this year” ends at the next first of Tishrei. The model uses a 355-day lunar year; the number is the day of the year the vow is made. Vows follow ordinary speech, and people count the year from Tishrei. Even one day counts, for he accepted the distress and has borne it. -/
namespace Talmud.AVowForThisYear
open Catalog

def paragraph6 : List String := ["ולנדרים", "וכו'", "ת\"ר", "המודר", "הנאה", "מחבירו", "לשנה", "מונה", "שנים", "עשר", "חודש", "מיום", "ליום", "ואם", "אמר", "לשנה", "זו", "אפילו", "לא", "עמד", "אלא", "בעשרים", "ותשעה", "באלול", "כיון", "שהגיע", "יום", "אחד", "בתשרי", "עלתה", "לו", "שנה"]
def paragraph7 : List String := ["אפי'", "למאן", "דאמר", "יום", "אחד", "בשנה", "אינו", "חשוב", "שנה", "לצעוריה", "נפשיה", "קביל", "עליה", "והא", "אצטער", "ליה"]
def paragraph8 : List String := ["ואימא", "ניסן", "בנדרים", "הלך", "אחר", "לשון", "בני", "אדם"]

def words : List String := paragraph6 ++ paragraph7 ++ paragraph8
abbrev vowDaysLeft (thisYear : Bool) (dayOfYear : Nat) : Nat := if thisYear then 355 - dayOfYear else 355

theorem textualCase (d : Nat) :
    ((words.drop 7).take 6 = ["מונה", "שנים", "עשר", "חודש", "מיום", "ליום"]) ∧
    (vowDaysLeft false d = 355 ∧ vowDaysLeft true 354 = 1 ∧ vowDaysLeft true (d + 1) < vowDaysLeft false d) := by
  refine ⟨by decide, ?_⟩
  simp [vowDaysLeft] <;> (try split) <;> omega

theorem consequence (k : Nat) :
    ((words.drop 50).take 6 = ["בנדרים", "הלך", "אחר", "לשון", "בני", "אדם"]) ∧
    (vowDaysLeft true 354 + k = 1 + k) := by
  refine ⟨by decide, ?_⟩
  simp [vowDaysLeft] <;> (try split) <;> omega

end Talmud.AVowForThisYear
