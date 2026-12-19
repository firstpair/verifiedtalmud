import VerifiedTalmud.Catalog
/-! 4b:3–4, 4b:5–6. Given a village supplying provisions, Rabbi Yehuda’s condition leaves advance reading dependent on actual assembly days. The concession rewards existing help. Number Sunday one through Shabbat seven. In reading-date order Wednesday precedes Tuesday and Shabbat precedes Friday, so the weekdays would run backwards in places. -/
namespace Talmud.ProvisionsAndReadingDays
open Catalog

def paragraph3 : List String := ["תא", "שמע", "א\"ר", "יהודה", "אימתי", "במקום", "שנכנסים", "בשני", "ובחמישי", "אבל", "מקום", "שאין", "נכנסים", "בשני", "ובחמישי", "אין", "קורין", "אותה", "אלא", "בזמנה", "ואי", "סלקא", "דעתך", "תקנתא", "דכרכין", "היא", "משום", "דאין", "נכנסים", "בשני", "ובחמישי", "מפסדי", "להו", "לכרכין"]
def paragraph4 : List String := ["לא", "תימא", "כדי", "שיספקו", "מים", "ומזון", "אלא", "אימא", "מפני", "שמספקים", "מים", "ומזון", "לאחיהם", "שבכרכין:"]
def paragraph5 : List String := ["כיצד", "חל", "להיות", "בשני", "בשבת", "כפרים", "ועיירות", "גדולות", "קורין", "בו", "ביום", "וכו':", "מאי", "שנא", "רישא", "דנקט", "סידורא", "דירחא", "ומאי", "שנא", "סיפא", "דנקט", "סידורא", "דיומי"]
def paragraph6 : List String := ["איידי", "דמיתהפכי", "ליה", "נקט", "סידורא", "דיומי:"]

def words : List String := paragraph3 ++ paragraph4 ++ paragraph5 ++ paragraph6
def advance (assembly supplies : Bool) := assembly && supplies
def villageDate (weekday : Nat) := if weekday = 1 then 11 else if weekday = 4 ∨ weekday = 7 then 12 else if weekday = 6 ∨ weekday = 3 then 13 else 14

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 2).take 2 = ["א\"ר", "יהודה"]) else
  false

theorem servicesAlreadyGiven (meeting : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 5).take 4 = ["במקום", "שנכנסים", "בשני", "ובחמישי"] ∧
     (words.drop 42).take 4 = ["מפני", "שמספקים", "מים", "ומזון"]) ∧
    (advance meeting true = meeting) := by
  refine ⟨by decide, ?_⟩
  cases meeting <;> decide

theorem weekdayOrder  :
    ((words.drop 64).take 2 = ["סידורא", "דירחא"] ∧
     (words.drop 72).take 3 = ["איידי", "דמיתהפכי", "ליה"]) ∧
    ([1,4,7,3,6,2,5].map villageDate = [11,12,12,13,13,14,14] ∧ villageDate 4 < villageDate 3 ∧ villageDate 7 < villageDate 6) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ProvisionsAndReadingDays
