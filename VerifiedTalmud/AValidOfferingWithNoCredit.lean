import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 5a:6–7, 5a:10. Use the retrospective identification of Rabbi Elazar at 5b:15 for the interlocutor. Reish Lakish distinguishes the position of Rabbi Eliezer adding the guilt offering to the exceptions. Restrict to a changed burnt or guilt offering. Compare Rabbi Zeira and Rabbi Yitzḥak bar Abba’s suggestion of credit for a deviating guilt offering with Abaye’s rejection by inference from a burnt offering. Keep fitness separate from credit. -/
namespace Talmud.AValidOfferingWithNoCredit
open Catalog

def paragraph6 : List String := ["אמר", "זהו", "שאומרין", "עליו", "אדם", "גדול", "הוא", "קאמינא", "אנא", "משנה", "שלימה", "ואת", "אמרת", "לי", "ר'", "אליעזר"]
def paragraph7 : List String := ["אלא", "אמר", "ריש", "לקיש", "אפתח", "אנא", "פתחא", "לנפשאי", "(דברים", "כג,", "כד)", "מוצא", "שפתיך", "וגו'", "האי", "נדבה", "נדר", "הוא", "כו'", "כדלעיל"]
def paragraph10 : List String := ["ואימא", "הבא", "בנדר", "ונדבה", "לייתי", "ולא", "לירצי", "אשם", "(נמי)", "ארצויי", "נמי", "לירצי"]
def context5bp15 : List String := ["יתבי", "רב", "נחמן", "ורב", "ששת", "ויתיב", "רב", "אדא", "בר", "מתנה", "גבייהו", "ויתבי", "וקאמרי", "הא", "דקאמר", "רבי", "אלעזר", "מצינו", "בבאין", "לאחר", "מיתה", "שהן", "כשרין", "ואין", "מרצין", "לימא", "ליה", "ריש", "לקיש", "הנהו", "נמי", "לייתו", "ולירצו"]
def context5ap8 : List String := ["יתיב", "רבי", "זירא", "ורבי", "יצחק", "בר", "אבא", "ויתיב", "אביי", "גבייהו", "ויתבי", "וקאמרי", "קשיא", "ליה", "לריש", "לקיש", "אשם", "דלא", "אתי", "לאחר", "מיתה", "ונסיב", "לה", "תלמודא", "מוצא", "שפתיך", "אימא", "הבא", "בנדר", "ובנדבה", "לייתי", "ולא", "לירצי", "אשם", "לא", "לייתי", "כלל"]
def context5ap11 : List String := ["אמר", "אביי", "אשם", "דמירצי", "לא", "מצית", "אמרת", "קל", "וחומר", "מעולה", "ומה", "עולה", "שאינה", "מכפרת", "אינה", "מרצה", "אשם", "שמכפר", "אינו", "דין", "שאינו", "מרצה"]
def context5ap5 : List String := ["א\"ל", "הרי", "מחלוקתך", "בצידו", "רבי", "אליעזר", "אומר", "אף", "האשם"]
def words : List String := paragraph6 ++ paragraph7 ++ paragraph10

def fit (includeGuilt guilt : Bool) := !(includeGuilt && guilt)
def creditWhenDeviating (guiltException guilt : Bool) := guiltException && guilt

def inPassage (p : Person) : Bool :=
  if p = «rabbi-shimon-b-lakish» then decide ((words.drop 18).take 2 = ["ריש", "לקיש"]) else
  if p = «rabbi-eliezer-b-hyrcanus» then decide ((words.drop 15).take 1 = ["אליעזר"]) else
  if p = «rabbi-elazar-b-pedat» then decide ((context5bp15.drop 15).take 2 = ["רבי", "אלעזר"]) else
  if p = «rav-zera» then decide ((context5ap8.drop 1).take 2 = ["רבי", "זירא"]) else
  if p = «rabbi-yitzhak-b-abba» then decide ((context5ap8.drop 3).take 4 = ["ורבי", "יצחק", "בר", "אבא"]) else
  if p = «abaye» then decide ((context5ap11.drop 0).take 2 = ["אמר", "אביי"]) else
  false

theorem wrongSideOfTheDispute (g : Bool) :
    (inPassage «rabbi-shimon-b-lakish» = true ∧
     inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     inPassage «rabbi-elazar-b-pedat» = true ∧
     (context5ap5.drop 7).take 2 = ["אף", "האשם"] ∧
     (words.drop 7).take 4 = ["קאמינא", "אנא", "משנה", "שלימה"] ∧
     (words.drop 20).take 4 = ["אפתח", "אנא", "פתחא", "לנפשאי"]) ∧
    (fit false g ≠ fit true g ↔ g = true) := by
  refine ⟨by decide, ?_⟩
  cases g <;> decide

theorem secondObjection (g : Bool) :
    (inPassage «rav-zera» = true ∧
     inPassage «rabbi-yitzhak-b-abba» = true ∧
     inPassage «abaye» = true ∧
     (context5ap11.drop 7).take 3 = ["קל", "וחומר", "מעולה"] ∧
     (words.drop 37).take 7 = ["הבא", "בנדר", "ונדבה", "לייתי", "ולא", "לירצי", "אשם"] ∧
     (words.drop 45).take 3 = ["ארצויי", "נמי", "לירצי"]) ∧
    ((fit false g = true ∧ creditWhenDeviating true g ≠ creditWhenDeviating false g) ↔ g = true) := by
  refine ⟨by decide, ?_⟩
  cases g <;> decide

end Talmud.AValidOfferingWithNoCredit
