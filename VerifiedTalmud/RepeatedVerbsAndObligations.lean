import VerifiedTalmud.Catalog
/-! 31b:1–8. The opening closes the comparison of lost property with loading and unloading when an owner is present. Then the two judicial examples use doubled wording to admit a fallback if the ordinary form is unavailable. This is the logical form of the textual extension. The two garment cases preserve their respective day and night schedules even for unauthorized pledges. The later extensions include the other town and the smaller gift. Test inclusion of either branch independently of the distinctions among them. -/
namespace Talmud.RepeatedVerbsAndObligations
open Catalog

def paragraph1 : List String := ["אבל", "הני", "תרתי", "דאיתא", "למרה", "בהדה", "אימא", "לא", "צריכא"]
def paragraph2 : List String := ["(במדבר", "לה,", "כא)", "מות", "יומת", "המכה", "אין", "לי", "אלא", "במיתה", "הכתובה", "בו", "מנין", "שאם", "אי", "אתה", "יכול", "להמיתו", "במיתה", "הכתובה", "בו", "שאתה", "רשאי", "להמיתו", "בכל", "מיתה", "שאתה", "יכול", "להמיתו", "ת\"ל", "מות", "יומת", "מ\"מ"]
def paragraph3 : List String := ["(דברים", "יג,", "טז)", "הכה", "תכה", "אין", "לי", "אלא", "בהכאה", "הכתובה", "בהן", "מנין", "שאם", "אי", "אתה", "יכול", "להמיתן", "בהכאה", "הכתובה", "בהן", "שאתה", "רשאי", "להכותן", "בכל", "הכאה", "שאתה", "יכול", "ת\"ל", "הכה", "תכה", "מ\"מ"]
def paragraph4 : List String := ["(דברים", "כד,", "יג)", "השב", "תשיב", "אין", "לי", "אלא", "שמשכנו", "ברשות", "ב\"ד", "משכנו", "שלא", "ברשות", "ב\"ד", "מנין", "ת\"ל", "השב", "תשיב", "מ\"מ"]
def paragraph5 : List String := ["(שמות", "כב,", "כה)", "חבל", "תחבול", "אין", "לי", "אלא", "שמשכנו", "ברשות", "משכנו", "שלא", "ברשות", "מנין", "ת\"ל", "חבל", "תחבול", "מ\"מ"]
def paragraph6 : List String := ["והני", "תרי", "קראי", "למה", "לי", "חד", "לכסות", "יום", "וחד", "לכסות", "לילה"]
def paragraph7 : List String := ["(דברים", "טו,", "ח)", "פתח", "תפתח", "אין", "לי", "אלא", "לעניי", "עירך", "לעניי", "עיר", "אחרת", "מנין", "ת\"ל", "פתח", "תפתח", "מכל", "מקום"]
def paragraph8 : List String := ["(דברים", "טו,", "י)", "נתן", "תתן", "אין", "לי", "אלא", "מתנה", "מרובה", "מתנה", "מועטת", "מנין", "ת\"ל", "נתן", "תתן", "מ\"מ"]

def words : List String := paragraph1 ++ paragraph2 ++ paragraph3 ++ paragraph4 ++ paragraph5 ++ paragraph6 ++ paragraph7 ++ paragraph8
def context31ap24 : List String := ["למה", "לי", "למכתב", "הני", "תרתי", "ולמה", "לי", "למכתב", "'", "אבידה", "צריכי", "דאי", "כתב", "רחמנא", "הני", "תרתי", "משום", "דצערא", "דמרה", "איתא", "צערא", "דידה", "איתא", "אבל", "אבידה", "דצערא", "דמרה", "איתא", "וצערא", "דידה", "ליתא", "אימא", "לא", "ואי", "אשמעינן", "אבידה", "משום", "דליתא", "למרה", "בהדה"]
inductive Clothes where
  | day | night
  deriving DecidableEq
def help (_ownerPresent : Bool) := true
def extended (ordinary alternative : Bool) := ordinary || alternative
def dueNow (garment : Clothes) (daytime _authorized : Bool) :=
  (garment == .day) == daytime
def give (_local _large : Bool) := true

theorem textualCase (alt : Bool) :
    ((words.drop 3).take 3 = ["דאיתא", "למרה", "בהדה"] ∧
     (words.drop 12).take 3 = ["מות", "יומת", "המכה"] ∧
     (words.drop 45).take 2 = ["הכה", "תכה"]) ∧
    (((context31ap24.drop 33).take 7 = ["ואי", "אשמעינן", "אבידה", "משום", "דליתא", "למרה", "בהדה"]) ∧ (help alt = true ∧ extended false alt = alt ∧ extended true alt = true)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases alt <;> decide

theorem consequence (c : Clothes) (d : Bool) :
    ((words.drop 76).take 2 = ["השב", "תשיב"] ∧
     (words.drop 96).take 2 = ["חבל", "תחבול"] ∧
     (words.drop 116).take 6 = ["חד", "לכסות", "יום", "וחד", "לכסות", "לילה"] ∧
     (words.drop 132).take 3 = ["לעניי", "עיר", "אחרת"] ∧
     (words.drop 151).take 2 = ["מתנה", "מועטת"]) ∧
    (dueNow c d false = dueNow c d true ∧ dueNow c d true ≠ dueNow c (!d) true ∧ give false d = give true true) := by
  refine ⟨by decide, ?_⟩
  cases c <;> cases d <;> decide

end Talmud.RepeatedVerbsAndObligations
