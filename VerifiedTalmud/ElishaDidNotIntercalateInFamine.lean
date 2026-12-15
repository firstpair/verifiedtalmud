import VerifiedTalmud.Catalog
/-! 12a:2–4. The first flag says the year was fit to be intercalated, the second that it was a year of famine. Rabbi infers fitness from the late ripening: even at Baal Shalisha only barley was ripe after the omer. Because it was a year of famine and everyone ran to the threshing floors, so a fit year is not intercalated in a famine. -/
namespace Talmud.ElishaDidNotIntercalateInFamine
open Catalog

def paragraph2 : List String := ["תניא", "רבי", "אומר", "(מלכים", "ב", "ד,", "מב)", "ואיש", "בא", "מבעל", "שלישה", "ויבא", "לאיש", "האלהים", "לחם", "בכורים", "עשרים", "לחם", "שעורים", "וגו'"]
def paragraph3 : List String := ["ואין", "לך", "קלה", "בכל", "ארץ", "ישראל", "לבשל", "פירותיה", "יותר", "מבעל", "שלישה", "ואף", "על", "פי", "כן", "לא", "בכרה", "אלא", "מין", "אחד", "שמא", "תאמר", "חטים", "תלמוד", "לומר", "שעורים", "שמא", "תאמר", "לפני", "העומר", "תלמוד", "לומר", "(מלכים", "ב", "ד,", "מב)", "תן", "לעם", "ויאכלו", "אחר", "העומר", "היה"]
def paragraph4 : List String := ["אמור", "מעתה", "ראויה", "היתה", "אותה", "שנה", "שתתעבר", "ומפני", "מה", "לא", "עיברה", "אלישע", "ששנת", "בצורת", "היתה", "והיו", "הכל", "רצין", "לבית", "הגרנות"]

def words : List String := paragraph2 ++ paragraph3 ++ paragraph4
abbrev intercalate (fitYear famine : Bool) : Bool := fitYear && !famine

def inPassage (p : Person) : Bool :=
  if p = «rabi» then decide ((words.drop 1).take 2 = ["רבי", "אומר"]) else
  if p = «elisha» then decide ((words.drop 73).take 1 = ["אלישע"]) else
  false

theorem textualCase (f : Bool) :
    (inPassage «rabi» = true ∧
     inPassage «elisha» = true ∧
     (words.drop 64).take 5 = ["ראויה", "היתה", "אותה", "שנה", "שתתעבר"]) ∧
    (intercalate f false = f) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

theorem consequence (f : Bool) :
    (inPassage «rabi» = true ∧
     inPassage «elisha» = true ∧
     (words.drop 74).take 3 = ["ששנת", "בצורת", "היתה"]) ∧
    (intercalate f true = false) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

end Talmud.ElishaDidNotIntercalateInFamine
