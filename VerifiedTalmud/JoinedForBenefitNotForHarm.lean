import VerifiedTalmud.Catalog
/-! 75b:3–4. The inner courtyard says: we joined with you to our benefit, not to our harm. The flag marks benefit. Rabbi Akiva (לר"ע) allows the outer courtyard to renounce its rights in favor of the inner one; the Rabbis hold there is no renunciation from courtyard to courtyard. The flag marks renunciation between courtyards. -/
namespace Talmud.JoinedForBenefitNotForHarm
open Catalog

def paragraph3 : List String := ["לרבנן", "נמי", "עירוב", "מרגילה", "דאמרה", "לתקוני", "שיתפתיך", "ולא", "לעוותי"]
def paragraph4 : List String := ["לר\"ע", "נמי", "תימא", "לתקוני", "שיתפתיך", "ולא", "לעוותי", "דאמרה", "לה", "מבטלינן", "לך", "רשותי", "ורבנן", "אין", "ביטול", "רשות", "מחצר", "לחצר"]

def words : List String := paragraph3 ++ paragraph4
abbrev claim (benefit : Bool) : Bool := benefit
abbrev renounce (p : Person) (betweenCourtyards : Bool) : Bool := decide (p = «rabbi-akiva») || !betweenCourtyards

def inPassage (p : Person) : Bool :=
  if p = «rabbi-akiva» then decide ((words.drop 9).take 1 = ["לר\"ע"]) else
  false

theorem textualCase (b : Bool) :
    (inPassage «rabbi-akiva» = true ∧
     (words.drop 4).take 5 = ["דאמרה", "לתקוני", "שיתפתיך", "ולא", "לעוותי"]) ∧
    (claim b = b ∧ renounce «rabbi-akiva» b = true) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

theorem consequence (c : Bool) :
    (inPassage «rabbi-akiva» = true ∧
     (words.drop 9).take 7 = ["לר\"ע", "נמי", "תימא", "לתקוני", "שיתפתיך", "ולא", "לעוותי"]) ∧
    (renounce «rabbi-akiva» c = true ∧ claim c = c) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

end Talmud.JoinedForBenefitNotForHarm
