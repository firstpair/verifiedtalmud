import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 54b:9. Number Sunday zero. Yom Kippur on Sunday would put the start of Sukkot five days later on Friday. Model only this local postponement. Rabbi Zeira’s report of the attribution to Rabbi Akiva by Rabbi Yehuda son of Rabbi Shimon ben Pazi raises the adjacent-day issue. In the alternative reckoning use 354 days and an extra 29 days in a leap year, without the adjustment. The respective weekday advances are four and five for every starting day. -/
namespace Talmud.TwoCalendarsAndAdjacentDays
open Catalog

def words : List String := ["לא", "קשיא", "הא", "רבנן", "הא", "אחרים", "היא"]

def context54bp8 : List String := ["ואמר", "רבי", "זירא", "כי", "הוינן", "בי", "רב", "בבבל", "הוה", "אמרי", "הא", "דתניא", "יום", "הכפורים", "שחל", "להיות", "ערב", "שבת", "לא", "היו", "תוקעין", "ובמוצאי", "שבת", "לא", "היו", "מבדילין", "דברי", "הכל", "היא", "כי", "סליקית", "להתם", "אשכחתיה", "לרבי", "יהודה", "בריה", "דר'", "שמעון", "בן", "פזי", "דיתיב", "וקאמר", "ר\"ע", "היא"]
def context54bp6 : List String := ["כי", "מקלעינן", "יום", "טוב", "ראשון", "בערב", "שבת", "מדחי", "דחינן", "ליה", "מאי", "טעמא", "כיון", "דאיקלע", "יו\"ט", "הראשון", "של", "חג", "להיות", "בע\"ש", "יוה\"כ", "אימת", "הוי", "בחד", "בשבת", "הלכך", "דחינן", "ליה"]
def context54bp10 : List String := ["דתניא", "אחרים", "אומרים", "אין", "בין", "עצרת", "לעצרת", "ואין", "בין", "ראש", "השנה", "לראש", "השנה", "אלא", "ארבעה", "ימים", "בלבד", "ואם", "היתה", "שנה", "מעוברת", "חמשה"]
def next (weekday duration : Nat) := (weekday + duration) % 7
def avoidSunday (day : Nat) := if day = 0 then 1 else day
def inPassage (p : Person) : Bool :=
  if p = «rav-zera» then decide ((context54bp8.drop 1).take 2 = ["רבי", "זירא"]) else
  if p = «rabbi-yehuda-son-of-rabbi-shimon-b-pazi» then decide ((context54bp8.drop 33).take 7 = ["לרבי", "יהודה", "בריה", "דר'", "שמעון", "בן", "פזי"]) else
  if p = «rabbi-akiva» then decide ((context54bp8.drop 42).take 1 = ["ר\"ע"]) else
  false

theorem textualCase  :
    (inPassage «rav-zera» = true ∧
     inPassage «rabbi-yehuda-son-of-rabbi-shimon-b-pazi» = true ∧
     inPassage «rabbi-akiva» = true ∧
     (words.drop 0).take 4 = ["לא", "קשיא", "הא", "רבנן"]) ∧
    (((context54bp6.drop 20).take 8 = ["יוה\"כ", "אימת", "הוי", "בחד", "בשבת", "הלכך", "דחינן", "ליה"]) ∧ (next 0 5 = 5 ∧ next (avoidSunday 0) 5 = 6)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (d : Nat) :
    ((words.drop 4).take 3 = ["הא", "אחרים", "היא"]) ∧
    (((context54bp10.drop 14).take 8 = ["ארבעה", "ימים", "בלבד", "ואם", "היתה", "שנה", "מעוברת", "חמשה"]) ∧ (next d 354 = next d 4 ∧ next d (354+29) = next d 5)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  unfold next; omega

end Talmud.TwoCalendarsAndAdjacentDays
