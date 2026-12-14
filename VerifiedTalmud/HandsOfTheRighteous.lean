import VerifiedTalmud.Catalog
/-! 5a:11–12. Count the hands named in each verse: one hand for heaven and earth, two for the Temple, the work of the righteous. The flags record a verse that speaks of hands in the plural and the reading that takes it of fingers. Rav Naḥman bar Yitzḥak gives that reading. -/
namespace Talmud.HandsOfTheRighteous
open Catalog

def paragraph11 : List String := ["דרש", "בר", "קפרא", "גדולים", "מעשה", "צדיקים", "יותר", "ממעשה", "שמים", "וארץ", "דאילו", "במעשה", "שמים", "וארץ", "כתיב", "(ישעיהו", "מח,", "יג)", "אף", "ידי", "יסדה", "ארץ", "וימיני", "טפחה", "שמים", "ואילו", "במעשה", "ידיהם", "של", "צדיקים", "כתיב", "(שמות", "טו,", "יז)", "מכון", "לשבתך", "פעלת", "ה'", "מקדש", "אדני", "כוננו", "ידיך"]
def paragraph12 : List String := ["השיב", "בבלי", "אחד", "ור'", "חייא", "שמו", "(תהלים", "צה,", "ה)", "ויבשת", "ידיו", "יצרו", "ידו", "כתיב", "והכתיב", "יצרו", "א\"ר", "נחמן", "בר", "יצחק", "יצרו", "אצבעותיו", "כדכתיב", "(תהלים", "ח,", "ד)", "כי", "אראה", "שמיך", "מעשה", "אצבעותיך", "ירח", "וכוכבים", "אשר", "כוננת"]

def words : List String := paragraph11 ++ paragraph12
abbrev objection (pluralHands readAsFingers : Bool) := pluralHands && !readAsFingers

def inPassage (p : Person) : Bool :=
  if p = «bar-kappara» then decide ((words.drop 0).take 3 = ["דרש", "בר", "קפרא"]) else
  if p = «rabbi-chiyya» then decide ((words.drop 46).take 2 = ["חייא", "שמו"]) else
  if p = «rav-nahman-b-yitzhak» then decide ((words.drop 59).take 3 = ["נחמן", "בר", "יצחק"]) else
  false

theorem textualCase (creation righteous : Nat) :
    (inPassage «bar-kappara» = true ∧
     inPassage «rabbi-chiyya» = true ∧
     inPassage «rav-nahman-b-yitzhak» = true ∧
     (words.drop 3).take 7 = ["גדולים", "מעשה", "צדיקים", "יותר", "ממעשה", "שמים", "וארץ"]) ∧
    (creation = 1 → righteous = 2 → creation < righteous) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (p f : Bool) :
    (inPassage «bar-kappara» = true ∧
     inPassage «rabbi-chiyya» = true ∧
     inPassage «rav-nahman-b-yitzhak» = true ∧
     (words.drop 62).take 2 = ["יצרו", "אצבעותיו"]) ∧
    (objection p f = true ↔ p = true ∧ f = false) := by
  refine ⟨by decide, ?_⟩
  cases p <;> cases f <;> decide

end Talmud.HandsOfTheRighteous
