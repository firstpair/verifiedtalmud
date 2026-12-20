import VerifiedTalmud.Catalog
/-! 89a:1. Use the timing of the declaration for the two calendar cases on opposite sides of the page. Rav Ḥisda associates the mishna with Rabbi Akiva. Abaye can reconcile Rabbi Yishmael by distinguishing a change of marital status made an explicit trigger. Measure an interval of independence by positive ticks, however short. Assume an otherwise eligible vow with no earlier annulment. A new attempt requires continuity as well as present authority. -/
namespace Talmud.ThirtyDaysAndAChangeOfStatus
open Catalog

def words : List String := ["נדרה", "והיא", "ברשות", "הבעל", "מפר", "לה", "כיצד", "אמרה", "הריני", "נזירה", "לאחר", "ל'", "אע\"פ", "שנתאלמנה", "או", "נתגרשה", "בתוך", "ל'", "הרי", "זה", "מופר", "נדרה", "בו", "ביום", "ונתגרשה", "בו", "ביום", "החזירה", "בו", "ביום", "אינו", "יכול", "להפר", "זה", "הכלל", "כל", "שיצאה", "לרשות", "עצמה", "שעה", "אחת", "אינו", "יכול", "להפר"]
def context89ap4 : List String := ["אמר", "רב", "חסדא", "מתני'", "ר'", "עקיבא", "היא", "אביי", "אמר", "אפילו", "תימא", "רבי", "ישמעאל", "מתניתין", "תליא", "נפשה", "ביומי", "ברייתא", "תליא", "נפשה", "בנישואין"]
def context88bp7 : List String := ["מתני׳", "(במדבר", "ל,", "י)", "ונדר", "אלמנה", "וגרושה", "יקום", "עליה", "כיצד", "אמרה", "הריני", "נזירה", "לאחר", "שלשים", "יום", "אע\"פ", "שנשאת", "בתוך", "ל'", "יום", "אינו", "יכול", "להפר"]
def context89ap2 : List String := ["גמ׳", "תניא", "אלמנה", "וגרושה", "שאמרה", "הריני", "נזירה", "לכשאנשא", "ונשאת", "ר'", "ישמעאל", "אומר", "יפר", "ור\"ע", "אומר", "לא", "יפר", "וסימנא", "ילל\"י", "אשת", "איש", "שאמרה", "הריני", "נזירה", "לכשאתגרש", "ונתגרשה", "ר'", "ישמעאל", "אומר", "לא", "יפר", "ורבי", "עקיבא", "אומר", "יפר"]


def testStatus (byEvent atVow atEvent : Bool) := if byEvent then atEvent else atVow
def canAct (inPower uninterrupted : Bool) := inPower && uninterrupted

def inPassage (p : Person) : Bool :=
  if p = «rav-chisda» then decide ((context89ap4.drop 0).take 3 = ["אמר", "רב", "חסדא"]) else
  if p = «rabbi-akiva» then decide ((context89ap4.drop 5).take 2 = ["עקיבא", "היא"]) else
  if p = «abaye» then decide ((context89ap4.drop 7).take 2 = ["אביי", "אמר"]) else
  if p = «rabbi-yishmael-b-elisha» then decide ((context89ap4.drop 11).take 2 = ["רבי", "ישמעאל"]) else
  false

theorem date (v e : Bool) :
    (inPassage «rav-chisda» = true ∧
     inPassage «rabbi-akiva» = true ∧
     inPassage «abaye» = true ∧
     inPassage «rabbi-yishmael-b-elisha» = true ∧
     (context88bp7.drop 11).take 5 = ["הריני", "נזירה", "לאחר", "שלשים", "יום"] ∧
     (context89ap2.drop 5).take 3 = ["הריני", "נזירה", "לכשאנשא"] ∧
     (words.drop 0).take 6 = ["נדרה", "והיא", "ברשות", "הבעל", "מפר", "לה"] ∧
     (words.drop 12).take 9 = ["אע\"פ", "שנתאלמנה", "או", "נתגרשה", "בתוך", "ל'", "הרי", "זה", "מופר"]) ∧
    (testStatus false v e ≠ testStatus true v e ↔ v ≠ e) := by
  refine ⟨by decide, ?_⟩
  cases v <;> cases e <;> decide

theorem gap (gap : Nat) :
    ((words.drop 27).take 6 = ["החזירה", "בו", "ביום", "אינו", "יכול", "להפר"] ∧
     (words.drop 36).take 5 = ["שיצאה", "לרשות", "עצמה", "שעה", "אחת"]) ∧
    (canAct true (decide (gap = 0)) = false ↔ 0 < gap) := by
  refine ⟨by decide, ?_⟩
  simp [canAct] <;> omega

end Talmud.ThirtyDaysAndAChangeOfStatus
