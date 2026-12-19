import VerifiedTalmud.Catalog
/-! 45a:6–8, 45a:12–13, 45a:17. For Rabbi Shimon’s altar case, record the bar on use, liability for misuse and the remaining linked liabilities. The first can follow separately by rabbinic rule. For this unscheduled obligation the donor classification alone separates the cases. This test is limited to the stated animal tithe. Follow the baraita in the discussion of Rabbi Yosei. For an individual Israelite intent matters, whereas communal acceptance and non-Israelite rejection are constant. -/
namespace Talmud.OutsideDonorsAndImpurity
open Catalog

def paragraph6 : List String := ["לא", "נהנין", "ולא", "מועלין:", "לא", "נהנין", "מדרבנן"]
def paragraph7 : List String := ["ולא", "מועלין", "דגמר", "מעילה", "חט", "חט", "מתרומה", "דבתרומה", "כתיב", "בני", "ישראל", "ולא", "עובדי", "כוכבים:"]
def paragraph8 : List String := ["ואין", "חייבין", "עליו", "משום", "פיגול", "נותר", "וטמא:", "מ\"ט", "דאתי", "פיגול", "עון", "עון", "מנותר"]
def paragraph12 : List String := ["הניחא", "למאן", "דאמר", "בתר", "מלמד", "אזלינן", "אלא", "למ\"ד", "בתר", "למד", "אזלינן", "מאי", "איכא", "למימר"]
def paragraph13 : List String := ["אלא", "מעשר", "בהמה", "חובה", "שאין", "קבוע", "לה", "זמן", "הוא", "וחובה", "שאין", "לה", "זמן", "קבוע", "ישראל", "מייתו", "עובדי", "כוכבים", "לא", "מייתו:"]
def paragraph17 : List String := ["ת\"ר", "דם", "שנטמא", "וזרקו", "בשוגג", "הורצה"]

def words : List String := paragraph6 ++ paragraph7 ++ paragraph8 ++ paragraph12 ++ paragraph13 ++ paragraph17
def context45ap4 : List String := ["ואין", "עושין", "תמורה", "ואין", "מביאין", "נסכים", "אבל", "קרבנן", "טעון", "נסכים", "דברי", "רבי", "שמעון"]
def context45ap5 : List String := ["אמר", "רבי", "יוסי", "רואה", "אני", "בכולן", "להחמיר", "שנאמר", "בהן", "לה'", "בד\"א", "בקדשי", "מזבח", "אבל", "בקדשי", "בדק", "הבית", "מועלין", "בהן:"]
def context45bp1 : List String := ["במזיד", "לא", "הורצה", "בד\"א", "ביחיד", "אבל", "בציבור", "בין", "בשוגג", "בין", "במזיד", "הורצה", "ובעובדי", "כוכבי'", "בין", "בשוגג", "ובין", "במזיד", "לא", "הורצה"]
def restrictions (rabbinic included : Bool) := (rabbinic || included,included,included)
def duty (israel fixedTime : Bool) := israel && !fixedTime
def accepted (israel publicGroup deliberate : Bool) := israel && (publicGroup || !deliberate)
def inPassage (p : Person) : Bool :=
  if p = «shimon-bar-yochai» then decide ((context45ap4.drop 10).take 3 = ["דברי", "רבי", "שמעון"]) else
  if p = «rabbi-yose-b-chalafta» then decide ((context45ap5.drop 0).take 7 = ["אמר", "רבי", "יוסי", "רואה", "אני", "בכולן", "להחמיר"]) else
  false

theorem benefit  :
    (inPassage «shimon-bar-yochai» = true ∧
     (words.drop 4).take 3 = ["לא", "נהנין", "מדרבנן"] ∧
     (words.drop 9).take 5 = ["דגמר", "מעילה", "חט", "חט", "מתרומה"] ∧
     (words.drop 29).take 5 = ["דאתי", "פיגול", "עון", "עון", "מנותר"]) ∧
    (restrictions true false = (true,false,false)) := by
  refine ⟨by decide, ?_⟩
  decide

theorem animalTithe  :
    (inPassage «shimon-bar-yochai» = true ∧
     (words.drop 40).take 5 = ["אלא", "למ\"ד", "בתר", "למד", "אזלינן"] ∧
     (words.drop 51).take 5 = ["חובה", "שאין", "קבוע", "לה", "זמן"]) ∧
    (duty true false = true ∧ duty false false = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem impureBlood (d : Bool) :
    (inPassage «rabbi-yose-b-chalafta» = true ∧
     (words.drop 69).take 5 = ["דם", "שנטמא", "וזרקו", "בשוגג", "הורצה"]) ∧
    (((context45bp1.drop 0).take 12 = ["במזיד", "לא", "הורצה", "בד\"א", "ביחיד", "אבל", "בציבור", "בין", "בשוגג", "בין", "במזיד", "הורצה"]) ∧ (accepted true false d = !d ∧ accepted true true d = true ∧ accepted false false d = false)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases d <;> decide

end Talmud.OutsideDonorsAndImpurity
