import VerifiedTalmud.Catalog
/-! 101b:4–5, 101b:7, 101b:19–20, 101b:21–22, 101b:24. Under Rabbi Yoḥanan’s explanation of Rabbi Shimon, compare the disqualified meal to a food one may give others. Hold prior fitness fixed and isolate when the difference matters. Rabbi Shimon ben Yehuda’s report permits benefit in this view. Either permission to feed others or a prior moment of fitness suffices here for classification as food, without licensing consumption. Take actual opportunity as a separate requirement. When daylight is insufficient the status at slaughter cannot by itself create that opportunity. For an otherwise suitable sacrifice apply the reformulation in the answer. Compare readiness with waiting for the act itself when the act never happened. Use the proposed answer on 102a for either class of sanctity. Compare an initial impediment with a defect at the later service after a genuine opportunity. -/
namespace Talmud.OpportunityForTheBloodService
open Catalog

def paragraph4 : List String := ["והא", "פיגל", "במנחה", "נמי", "אוכל", "שאי", "אתה", "יכול", "להאכילו", "לאחרים", "הוא"]
def paragraph5 : List String := ["אי", "הכי", "בשר", "בחלב", "נמי", "תיפוק", "ליה", "דאוכל", "שאתה", "יכול", "להאכילו", "לאחרים", "הוא"]
def paragraph7 : List String := ["חדא", "ועוד", "קאמר", "חדא", "דאוכל", "שאתה", "יכול", "להאכילו", "לאחרים", "הוא", "ועוד", "לדידיה", "נמי", "היתה", "לו", "שעת", "הכושר"]
def paragraph19 : List String := ["והא", "לן", "לפני", "זריקה", "דמצוה", "למיזרקיה", "ואי", "בעי", "זרק", "וקתני", "דאין", "מטמא", "טומאת", "אוכלין"]
def paragraph20 : List String := ["הכא", "במאי", "עסקינן", "שלא", "היתה", "שהות", "ביום", "למיזרקיה"]
def paragraph21 : List String := ["אבל", "היתה", "לו", "שהות", "ביום", "מאי", "מטמא", "טומאת", "אוכלין"]
def paragraph22 : List String := ["אדתני", "לן", "לאחר", "זריקה", "מטמא", "טומאת", "אוכלין", "ליפלוג", "בדידה", "במה", "דברים", "אמורים", "שלא", "היתה", "לו", "שהות", "ביום", "אבל", "היתה", "לו", "שהות", "ביום", "מטמא", "טומאת", "אוכלין"]
def paragraph24 : List String := ["והא", "פיגל", "בין", "בקדשי", "קדשים", "בין", "בקדשים", "קלים", "מצוה", "למיזרקיה"]
def context101bp2 : List String := ["ר'", "שמעון", "אומר", "כולן", "אין", "מטמאין", "טומאת", "אוכלין", "ומודה", "ר'", "שמעון", "בבשר", "בחלב", "שמטמא", "טומאת", "אוכלין", "הואיל", "והיתה", "לו", "שעת", "הכושר"]
def context101bp3 : List String := ["ואמר", "רב", "אסי", "אמר", "ר'", "יוחנן", "מאי", "טעמא", "דר'", "שמעון", "(ויקרא", "יא,", "לד)", "מכל", "האוכל", "אשר", "יאכל", "אוכל", "שאתה", "יכול", "להאכילו", "לאחרים", "קרוי", "אוכל", "אוכל", "שאי", "אתה", "יכול", "להאכילו", "לאחרים", "אינו", "קרוי", "אוכל"]
def context101bp6 : List String := ["דתניא", "ר'", "שמעון", "בן", "יהודה", "אומר", "משום", "רבי", "שמעון", "בשר", "בחלב", "אסור", "באכילה", "ומותר", "בהנאה", "שנאמר", "(דברים", "יד,", "כא)", "כי", "עם", "קדוש", "אתה", "לה'", "אלהיך", "לא", "תבשל", "גדי", "בחלב", "אמו", "ולהלן", "הוא", "אומר", "(שמות", "כב,", "ל)", "ואנשי", "קודש", "תהיון", "לי", "ובשר", "בשדה", "טריפה", "לא", "תאכלו", "מה", "להלן", "אסור", "באכילה", "ומותר", "בהנאה", "אף", "כאן", "אסור", "באכילה", "ומותר", "בהנאה"]
def context101ap17 : List String := ["אמר", "רבי", "אושעיא", "שמעתי", "פיגל", "במנחה", "לרבי", "שמעון", "אינו", "מטמא", "טומאת", "אוכלין", "דתנן", "הערלה", "וכלאי", "הכרם"]
def context101bp23 : List String := ["הכי", "נמי", "קאמר", "לן", "קודם", "שיראה", "לזריקה", "אינו", "מטמא", "טומאת", "אוכלין", "לאחר", "שיראה", "לזריקה", "מטמא", "טומאת", "אוכלין"]
def context102ap1 : List String := ["ואי", "בעי", "זריק", "וקתני", "דאינו", "מטמא", "טומאת", "אוכלין", "מאי", "לאו", "דפיגל", "בזריקה", "לא", "דפיגל", "בשחיטה"]
def words : List String := paragraph4 ++ paragraph5 ++ paragraph7 ++ paragraph19 ++ paragraph20 ++ paragraph21 ++ paragraph22 ++ paragraph24

def food (canFeed formerlyFit : Bool) := canFeed || formerlyFit
def ready (timeLeft defectiveAtSlaughter : Bool) := timeLeft && !defectiveAtSlaughter

def inPassage (p : Person) : Bool :=
  if p = «shimon-bar-yochai» then decide ((context101bp2.drop 1).take 7 = ["שמעון", "אומר", "כולן", "אין", "מטמאין", "טומאת", "אוכלין"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((context101bp3.drop 5).take 3 = ["יוחנן", "מאי", "טעמא"]) else
  if p = «rabbi-shimon-b-yehudah» then decide ((context101bp6.drop 2).take 4 = ["שמעון", "בן", "יהודה", "אומר"]) else
  false

theorem others (earlier : Bool) :
    (inPassage «shimon-bar-yochai» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (context101ap17.drop 3).take 9 = ["שמעתי", "פיגל", "במנחה", "לרבי", "שמעון", "אינו", "מטמא", "טומאת", "אוכלין"] ∧
     (words.drop 0).take 11 = ["והא", "פיגל", "במנחה", "נמי", "אוכל", "שאי", "אתה", "יכול", "להאכילו", "לאחרים", "הוא"] ∧
     (words.drop 11).take 5 = ["אי", "הכי", "בשר", "בחלב", "נמי"]) ∧
    (food false earlier ≠ food true earlier ↔ earlier = false) := by
  refine ⟨by decide, ?_⟩
  cases earlier <;> decide

theorem twoReasons (a b : Bool) :
    (inPassage «rabbi-shimon-b-yehudah» = true ∧
     (words.drop 27).take 14 = ["חדא", "דאוכל", "שאתה", "יכול", "להאכילו", "לאחרים", "הוא", "ועוד", "לדידיה", "נמי", "היתה", "לו", "שעת", "הכושר"]) ∧
    (food true a = true ∧ food b true = true ∧ food false false = false) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

theorem daylight (d : Bool) :
    ((words.drop 45).take 2 = ["דמצוה", "למיזרקיה"] ∧
     (words.drop 58).take 5 = ["שלא", "היתה", "שהות", "ביום", "למיזרקיה"]) ∧
    (ready false d = false ∧ ready true d = !d) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

theorem interval (t : Bool) :
    ((context101bp23.drop 11).take 6 = ["לאחר", "שיראה", "לזריקה", "מטמא", "טומאת", "אוכלין"] ∧
     (words.drop 63).take 6 = ["אבל", "היתה", "לו", "שהות", "ביום", "מאי"] ∧
     (words.drop 79).take 2 = ["ליפלוג", "בדידה"]) ∧
    (food false (ready t false) ≠ food false false ↔ t = true) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

theorem earlyDefect (t : Bool) :
    ((context102ap1.drop 12).take 3 = ["לא", "דפיגל", "בשחיטה"] ∧
     (words.drop 99).take 8 = ["בין", "בקדשי", "קדשים", "בין", "בקדשים", "קלים", "מצוה", "למיזרקיה"]) ∧
    (ready t true ≠ ready t false ↔ t = true) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

end Talmud.OpportunityForTheBloodService
