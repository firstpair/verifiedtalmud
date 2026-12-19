import VerifiedTalmud.Catalog
/-! 35b:11. Assume disclosure would alert the sage to the forbidden union. Compare Rav Naḥman and Rav Pappa for this particular attempted release, allowing separately for a public setting and a binding public condition. In the answer from Ameimar, consent of the many blocks elective release even on the permissive view of a public vow. Leave the subsequent mitzva exception outside this test. -/
namespace Talmud.WhatProtectsThePriestsVow
open Catalog

def words : List String := ["תנן", "הנושא", "נשים", "בעבירה", "פסול", "עד", "שידור", "הנאה", "ותני", "עלה", "נודר", "ועובד", "יורד", "ומגרש", "ואי", "אמרת", "אינו", "צריך", "לפרט", "את", "הנדר", "ליחוש", "דילמא", "אזיל", "לגבי", "חכם", "ושרי", "ליה"]

def context35bp9 : List String := ["רב", "נחמן", "אמר", "אינו", "צריך", "דאי", "אמרת", "צריך", "זימנין", "דגייז", "ליה", "לדיבוריה", "וחכם", "מאי", "דשמע", "מיפר"]
def context35bp10 : List String := ["רב", "פפא", "אמר", "צריך", "משום", "מילתא", "דאיסורא"]
def context36ap2 : List String := ["דמדרינן", "ליה", "על", "דעת", "רבים", "דאמר", "אמימר", "הלכתא", "אפילו", "למאן", "דאמר", "נדר", "שהודר", "ברבים", "יש", "לו", "הפרה", "על", "דעת", "רבים", "אין", "לו", "הפרה"]
def context36ap1 : List String := ["דמדרינן", "ליה", "ברבים", "הניחא", "למאן", "דאמר", "נדר", "שהודר", "ברבים", "אין", "לו", "הפרה", "אלא", "למאן", "דאמר", "יש", "לו", "הפרה", "מאי", "איכא", "למימר"]
def context36ap3 : List String := ["והני", "מילי", "לדבר", "הרשות", "אבל", "לדבר", "מצוה", "יש", "לו", "הפרה", "כי", "ההוא", "מקרי", "דרדקי", "דאדריה", "רב", "אחא", "על", "דעת", "רבים", "דהוה", "פשע", "בינוקי", "ואהדריה", "רבינא", "דלא", "אישתכח", "דדייק", "כוותיה:"]
def loophole (details audienceBars consent : Bool) := !details && !audienceBars && !consent
def inPassage (p : Person) : Bool :=
  if p = «rav-nachman-b-yaakov» then decide ((context35bp9.drop 0).take 5 = ["רב", "נחמן", "אמר", "אינו", "צריך"]) else
  if p = «rav-pappa» then decide ((context35bp10.drop 0).take 4 = ["רב", "פפא", "אמר", "צריך"]) else
  if p = «amemar» then decide ((context36ap2.drop 5).take 3 = ["דאמר", "אמימר", "הלכתא"]) else
  false

theorem textualCase (bars condn : Bool) :
    (inPassage «rav-nachman-b-yaakov» = true ∧
     inPassage «rav-pappa» = true ∧
     (words.drop 4).take 4 = ["פסול", "עד", "שידור", "הנאה"] ∧
     (words.drop 10).take 4 = ["נודר", "ועובד", "יורד", "ומגרש"] ∧
     (words.drop 21).take 7 = ["ליחוש", "דילמא", "אזיל", "לגבי", "חכם", "ושרי", "ליה"]) ∧
    (loophole false bars condn ≠ loophole true bars condn ↔ bars = false ∧ condn = false) := by
  refine ⟨by decide, ?_⟩
  cases bars <;> cases condn <;> decide

theorem consequence (condn : Bool) :
    (inPassage «amemar» = true ∧
     (words.drop 14).take 7 = ["ואי", "אמרת", "אינו", "צריך", "לפרט", "את", "הנדר"]) ∧
    (((context36ap1.drop 6).take 6 = ["נדר", "שהודר", "ברבים", "אין", "לו", "הפרה"] ∧ (context36ap2.drop 8).take 15 = ["אפילו", "למאן", "דאמר", "נדר", "שהודר", "ברבים", "יש", "לו", "הפרה", "על", "דעת", "רבים", "אין", "לו", "הפרה"] ∧ (context36ap3.drop 0).take 4 = ["והני", "מילי", "לדבר", "הרשות"]) ∧ (loophole false false condn = false ↔ condn = true)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases condn <;> decide

end Talmud.WhatProtectsThePriestsVow
