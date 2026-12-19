import VerifiedTalmud.Catalog
/-! 20b:1, 20b:6–8, 20b:13–14, 20b:15–16, 20b:17. Assume a nonempty interval from dawn until the stars appear and an earlier nighttime instant. The counted observation can start at the former only. For validity, take all listed acts as daytime obligations. Arbitrary instants within the legal day give the same result, regardless of preferred hour. The verbal analogy for the bulls and juxtaposition for tithes each transmit a day requirement. Neither route requires a nighttime exception. Grant the link from slaughter to laying hands and from waving to bringing near. An accepted link preserves its source’s time condition. Carry the time for judgment through the shared word Torah, completing the derivation on the following page. -/
namespace Talmud.CountingAndDaytimeRites
open Catalog

def paragraph1 : List String := ["ספירה", "ביממא", "היא:"]
def paragraph6 : List String := ["מתני׳", "כל", "היום", "כשר", "לקריאת", "המגילה", "ולקריאת", "ההלל", "ולתקיעת", "שופר", "ולנטילת", "לולב", "ולתפלת", "המוספין", "ולמוספין"]
def paragraph7 : List String := ["ולוידוי", "הפרים", "ולוידוי", "מעשר", "ולוידוי", "יוהכ\"פ"]
def paragraph8 : List String := ["לסמיכה", "לשחיטה", "לתנופה", "להגשה", "לקמיצה", "ולהקטרה", "למליקה", "ולקבלה", "ולהזיה"]
def paragraph13 : List String := ["ולוידוי", "פרים", "דיליף", "כפרה", "כפרה", "מיום", "הכפורים", "דתניא", "גבי", "יוה\"כ", "(ויקרא", "טז,", "ו)", "וכפר", "בעדו", "ובעד", "ביתו", "בכפרת", "דברים", "הכתוב", "מדבר", "וכפרה", "ביממא", "הוא", "דכתיב", "(ויקרא", "טז,", "ל)", "ביום", "הזה", "יכפר", "עליכם:"]
def paragraph14 : List String := ["ולוידוי", "מעשר", "וכו':", "דכתיב", "(דברים", "כו,", "יג)", "ואמרת", "לפני", "ה'", "אלהיך", "בערתי", "הקדש", "מן", "הבית", "וסמיך", "ליה", "היום", "הזה", "ה'", "אלהיך", "מצוך:"]
def paragraph15 : List String := ["לסמיכה", "ולשחיטה:", "דכתיב", "(ויקרא", "ג,", "ח)", "וסמך", "ושחט", "וכתיב", "בה", "בשחיטה", "(ויקרא", "יט,", "ו)", "ביום", "זבחכם", "ולתנופה", "דכתיב", "(ויקרא", "כג,", "יב)", "ביום", "הניפכם", "את", "העומר"]
def paragraph16 : List String := ["ולהגשה", "דאיתקש", "לתנופה", "דכתיב", "(במדבר", "ה,", "כה)", "ולקח", "הכהן", "מיד", "האשה", "את", "מנחת", "הקנאות", "והניף", "והקריב", "ולמליקה", "ולקמיצה", "ולהקטרה", "ולהזיה", "דכתיב", "(ויקרא", "ז,", "לח)", "ביום", "צוותו", "את", "בני", "ישראל"]
def paragraph17 : List String := ["ולהשקיית", "סוטה", "אתיא", "תורה", "תורה", "כתיב", "הכא", "(במדבר", "ה,", "ל)", "ועשה", "לה", "הכהן", "את", "כל", "התורה", "הזאת", "וכתיב", "התם", "(דברים", "יז,", "יא)", "על", "פי", "התורה", "אשר", "יורוך", "ועל", "המשפט"]

def words : List String := paragraph1 ++ paragraph6 ++ paragraph7 ++ paragraph8 ++ paragraph13 ++ paragraph14 ++ paragraph15 ++ paragraph16 ++ paragraph17
def context20ap13 : List String := ["והא", "ביממא", "לא", "מצי", "טבלה", "דכתיב", "(ויקרא", "טו,", "כו)", "כל", "ימי", "זובה", "כמשכב", "נדתה", "יהיה", "לה", "בליליא", "מיהת", "ליעביד", "מקצת", "שימור", "ותיטבול", "קמ\"ל", "כיון", "דבעיא", "ספירה"]
def context21ap1 : List String := ["מה", "משפט", "ביום", "אף", "כאן", "ביום:"]
def daylight (dawn stars now : Nat) := decide (dawn ≤ now ∧ now < stars)
def window (dayAct isDay : Bool) := dayAct == isDay
def derived (sourceDay link : Bool) := sourceDay && link

theorem countAtDawn (night dawn stars : Nat) :
    ((words.drop 0).take 3 = ["ספירה", "ביממא", "היא:"]) ∧
    (((context20ap13.drop 23).take 3 = ["כיון", "דבעיא", "ספירה"]) ∧ (night < dawn → dawn < stars → daylight dawn stars night = false ∧ daylight dawn stars dawn = true)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  simp [daylight] <;> omega

theorem allDay (d s x y : Nat) :
    ((words.drop 4).take 5 = ["כל", "היום", "כשר", "לקריאת", "המגילה"] ∧
     (words.drop 18).take 2 = ["ולוידוי", "הפרים"] ∧
     (words.drop 24).take 2 = ["לסמיכה", "לשחיטה"]) ∧
    (d ≤ x → x < s → d ≤ y → y < s → daylight d s x = daylight d s y ∧ daylight d s x = true) := by
  refine ⟨by decide, ?_⟩
  intro hd hx he hy; simp [daylight, hd, hx, he, hy]

theorem confessions  :
    ((words.drop 50).take 4 = ["בכפרת", "דברים", "הכתוב", "מדבר"] ∧
     (words.drop 80).take 4 = ["וסמיך", "ליה", "היום", "הזה"]) ∧
    (derived (derived true true) true = derived true true ∧ window true false = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem nearOffering (day : Bool) :
    ((words.drop 93).take 2 = ["וסמך", "ושחט"] ∧
     (words.drop 112).take 3 = ["ולהגשה", "דאיתקש", "לתנופה"]) ∧
    (derived day true = day) := by
  refine ⟨by decide, ?_⟩
  cases day <;> decide

theorem judgment  :
    ((words.drop 163).take 7 = ["על", "פי", "התורה", "אשר", "יורוך", "ועל", "המשפט"]) ∧
    (((context21ap1.drop 0).take 6 = ["מה", "משפט", "ביום", "אף", "כאן", "ביום:"]) ∧ (window (derived true true) true = true ∧ window (derived true true) false = false)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  decide

end Talmud.CountingAndDaytimeRites
