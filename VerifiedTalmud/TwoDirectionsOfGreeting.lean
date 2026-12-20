import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 21b:9, 21b:10, 21b:19, 21b:20. Follow Rav Idi bar Avin’s distinction for relatives other than parents. Track the mourner initiating a greeting first and an informed visitor initiating one second. In the specified interval take the alternatives to be an intentional home visit for condolence or a chance encounter in the market. Only the latter with quiet, serious words fits the qualification. For arrival during the seven days compare the initial three-day rule as qualified by Rabbi Ḥiyya bar Abba in Rabbi Yoḥanan’s name with Rabbi Shimon’s wider time limit. Hold the presence condition fixed to isolate time. Model the first proposed resolution on 22a. A visit by the head can affect the first rule only for an early nearby arrival and when the head is absent from home. Further objections there are left open. -/
namespace Talmud.TwoDirectionsOfGreeting
open Catalog

def paragraph9 : List String := ["ורמינהו", "המוצא", "את", "חבירו", "אבל", "בתוך", "ל'", "יום", "מדבר", "עמו", "תנחומין", "ואינו", "שואל", "בשלומו", "לאחר", "ל'", "יום", "שואל", "בשלומו", "ואינו", "מדבר", "עמו", "תנחומין"]
def paragraph10 : List String := ["מתה", "אשתו", "ונשא", "אשה", "אחרת", "אינו", "רשאי", "ליכנס", "לביתו", "לדבר", "עמו", "תנחומין", "מצאו", "בשוק", "אומר", "לו", "בשפה", "רפה", "ובכובד", "ראש"]
def paragraph19 : List String := ["אמר", "מר", "ג'", "ימים", "הראשונים", "בא", "ממקום", "קרוב", "מונה", "עמהן", "א\"ר", "חייא", "בר", "אבא", "א\"ר", "יוחנן", "והוא", "שיש", "גדול", "הבית", "בבית"]
def paragraph20 : List String := ["איבעיא", "להו"]
def context21bp11 : List String := ["אמר", "רב", "אידי", "בר", "אבין", "הוא", "שואל", "בשלום", "אחרים", "שאחרים", "שרויין", "בשלום", "אחרים", "אין", "שואלין", "בשלומו", "שהוא", "אינו", "שרוי", "בשלום"]
def context21bp8 : List String := ["מג'", "ועד", "ז'", "משיב", "ואינו", "שואל", "מכאן", "ואילך", "שואל", "ומשיב", "כדרכו"]
def context21bp16 : List String := ["לא", "קשיא", "הא", "באביו", "ואמו", "הא", "בשאר", "קרובים"]
def context21bp18 : List String := ["ת\"ר", "אבל", "ג'", "ימים", "הראשונים", "בא", "ממקום", "קרוב", "מונה", "עמהן", "בא", "ממקום", "רחוק", "מונה", "לעצמו", "מכאן", "ואילך", "אפי'", "בא", "ממקום", "קרוב", "מונה", "לעצמו", "ר\"ש", "אומר", "אפי'", "בא", "ביום", "השביעי", "ממקום", "קרוב", "מונה", "עמהן"]
def context22ap1 : List String := ["הלך", "גדול", "הבית", "לבית", "הקברות", "מהו"]
def context22ap2 : List String := ["תא", "שמע", "דאמר", "רבי", "חייא", "בר", "אבא", "אמר", "רבי", "יוחנן", "אפילו", "הלך", "גדול", "הבית", "לבית", "הקברות", "מונה", "עמהן", "מונה", "עמהן", "והתניא", "מונה", "לעצמו"]
def words : List String := paragraph9 ++ paragraph10 ++ paragraph19 ++ paragraph20

def greeting (afterWeek withinThirty : Bool) := (afterWeek, !withinThirty)
def joins (near early headPresent : Bool) := near && early && headPresent
def countsAsPresent (home cemetery : Bool) := home || cemetery

def inPassage (p : Person) : Bool :=
  if p = «rav-idi-bar-avin-unspecified» then decide ((context21bp11.drop 0).take 5 = ["אמר", "רב", "אידי", "בר", "אבין"]) else
  if p = «rabbi-chiyya-b-abba» then decide ((words.drop 54).take 3 = ["חייא", "בר", "אבא"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 58).take 6 = ["יוחנן", "והוא", "שיש", "גדול", "הבית", "בבית"]) else
  if p = «shimon-bar-yochai» then decide ((context21bp18.drop 23).take 2 = ["ר\"ש", "אומר"]) else
  false

theorem direction (a t : Bool) :
    (inPassage «rav-idi-bar-avin-unspecified» = true ∧
     (context21bp8.drop 6).take 5 = ["מכאן", "ואילך", "שואל", "ומשיב", "כדרכו"] ∧
     (context21bp16.drop 2).take 6 = ["הא", "באביו", "ואמו", "הא", "בשאר", "קרובים"] ∧
     (words.drop 5).take 9 = ["בתוך", "ל'", "יום", "מדבר", "עמו", "תנחומין", "ואינו", "שואל", "בשלומו"]) ∧
    ((greeting a t).1 = true ∧ (greeting a t).2 = false ↔ a = true ∧ t = true) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases t <;> decide

theorem remarriage (market restrained : Bool) :
    ((words.drop 28).take 7 = ["אינו", "רשאי", "ליכנס", "לביתו", "לדבר", "עמו", "תנחומין"] ∧
     (words.drop 35).take 8 = ["מצאו", "בשוק", "אומר", "לו", "בשפה", "רפה", "ובכובד", "ראש"]) ∧
    ((market && restrained) = false ↔ market = false ∨ restrained = false) := by
  refine ⟨by decide, ?_⟩
  cases market <;> cases restrained <;> decide

theorem arrival (n e p : Bool) :
    (inPassage «rabbi-chiyya-b-abba» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «shimon-bar-yochai» = true ∧
     (words.drop 45).take 8 = ["ג'", "ימים", "הראשונים", "בא", "ממקום", "קרוב", "מונה", "עמהן"] ∧
     (words.drop 59).take 5 = ["והוא", "שיש", "גדול", "הבית", "בבית"]) ∧
    (joins n e p ≠ joins n true p ↔ n = true ∧ p = true ∧ e = false) := by
  refine ⟨by decide, ?_⟩
  cases n <;> cases e <;> cases p <;> decide

theorem cemetery (n e h c : Bool) :
    (inPassage «rabbi-chiyya-b-abba» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (context22ap1.drop 0).take 6 = ["הלך", "גדול", "הבית", "לבית", "הקברות", "מהו"] ∧
     (context22ap2.drop 10).take 8 = ["אפילו", "הלך", "גדול", "הבית", "לבית", "הקברות", "מונה", "עמהן"] ∧
     (words.drop 64).take 2 = ["איבעיא", "להו"]) ∧
    (joins n e (countsAsPresent h c) ≠ joins n e h ↔ n = true ∧ e = true ∧ h = false ∧ c = true) := by
  refine ⟨by decide, ?_⟩
  cases n <;> cases e <;> cases h <;> cases c <;> decide

end Talmud.TwoDirectionsOfGreeting
