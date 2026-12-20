import VerifiedTalmud.Catalog
/-! 112a:4. For disputed accounts after thirty days, encode a divorce document and ḥalitza in that order. Both arrangements call for a document, but the woman’s denial also calls for release. In the stated direction of dispute keep his first affirmative statement. Compare the two final requirements with the outcome of discarding that statement. Rabbi Ami and Rav Ashi then discuss the scope of the document. -/
namespace Talmud.TwoAccountsAfterThirtyDays
open Catalog

def words : List String := ["היא", "אומרת", "נבעלתי", "והוא", "אומר", "לא", "בעלתי", "הרי", "זה", "יוציא", "בגט", "הוא", "אומר", "בעלתי", "והיא", "אומרת", "לא", "נבעלתי", "אע\"פ", "שחזר", "ואמר", "לא", "בעלתי", "צריך", "גט", "וחליצה"]
def context112ap3 : List String := ["מיתיבי", "יבמה", "שאמרה", "בתוך", "שלשים", "יום", "לא", "נבעלתי", "בין", "שהוא", "אומר", "בעלתי", "בין", "שהוא", "אומר", "לא", "בעלתי", "כופין", "אותו", "שיחלוץ", "לה", "לאחר", "שלשים", "יום", "מבקשין", "הימנו", "שיחלוץ", "לה"]
def context112ap5 : List String := ["אמר", "רבי", "אמי", "צריכה", "חליצה", "עם", "גיטה", "רב", "אשי", "אמר", "התם", "גט", "לזיקתו", "הכא", "גט", "לביאתו"]


def instruments (herAffirmation hisFirst : Bool) :=
  (herAffirmation || hisFirst, !herAffirmation)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-ammi» then decide ((context112ap5.drop 0).take 3 = ["אמר", "רבי", "אמי"]) else
  if p = «rav-ashi» then decide ((context112ap5.drop 7).take 3 = ["רב", "אשי", "אמר"]) else
  false

theorem oppositeReports (a : Bool) :
    ((context112ap3.drop 21).take 7 = ["לאחר", "שלשים", "יום", "מבקשין", "הימנו", "שיחלוץ", "לה"] ∧
     (words.drop 0).take 7 = ["היא", "אומרת", "נבעלתי", "והוא", "אומר", "לא", "בעלתי"]) ∧
    ((instruments a (!a)).1 = true ∧ (instruments a (!a)).2 ≠ (instruments (!a) a).2) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

theorem retractedAssertion :
    (inPassage «rabbi-ammi» = true ∧
     inPassage «rav-ashi» = true ∧
     (words.drop 18).take 8 = ["אע\"פ", "שחזר", "ואמר", "לא", "בעלתי", "צריך", "גט", "וחליצה"]) ∧
    (instruments false true = (true,true) ∧ instruments false false = (false,true)) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TwoAccountsAfterThirtyDays
