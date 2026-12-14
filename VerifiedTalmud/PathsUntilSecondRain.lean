import VerifiedTalmud.Catalog
/-! 81b:7–9. The first flag marks taking a pebble, the case to which Rav Aḥa bar Yaakov limits the rule. The third flag marks the local fields of which Rav Pappa speaks, where even dew does harm. -/
namespace Talmud.PathsUntilSecondRain
open Catalog

def paragraph7 : List String := ["ונפנין", "לאחורי", "הגדר", "ואפילו", "בשדה", "שהיא", "מלאה", "כרכום", "אמר", "רב", "אחא", "בר", "יעקב", "לא", "נצרכה", "אלא", "ליטול", "הימנו", "צרור", "אמר", "רב", "חסדא", "ואפילו", "בשבת", "מר", "זוטרא", "חסידא", "שקיל", "ומהדר", "וא\"ל", "לשמעיה", "(למחר)", "זיל", "שירקיה:"]
def paragraph8 : List String := ["ומהלכין", "בשבילי", "הרשות", "עד", "שתרד", "רביעה", "שניה", "אמר", "רב", "פפא", "והאי", "דידן", "אפילו", "טל", "קשי", "לה:"]
def paragraph9 : List String := ["ומסלקין", "לצידי", "הדרכים", "מפני", "יתידות", "הדרכים", "שמואל", "ורב", "יהודה", "הוו", "שקלי", "ואזלי", "באורחא", "הוה", "מסתלק", "שמואל", "לצידי", "הדרכים", "א\"ל", "רב", "יהודה", "תנאין", "שהתנה", "יהושע", "אפילו", "בבבל", "א\"ל", "שאני", "אומר", "אפילו", "בחוצה", "לארץ"]

def words : List String := paragraph7 ++ paragraph8 ++ paragraph9
abbrev mayTake (pebble _sabbath : Bool) := pebble
abbrev mayWalk (secondRain dew nearby : Bool) := !secondRain && !(nearby && dew)

def inPassage (p : Person) : Bool :=
  if p = «rav-aha-b-yaakov» then decide ((words.drop 10).take 3 = ["אחא", "בר", "יעקב"]) else
  if p = «rav-chisda» then decide ((words.drop 21).take 1 = ["חסדא"]) else
  if p = «rav-pappa» then decide ((words.drop 43).take 1 = ["פפא"]) else
  if p = «shmuel-(amora)» then decide ((words.drop 56).take 3 = ["שמואל", "ורב", "יהודה"]) else
  if p = «rav-yehudah-b-yechezkel» then decide ((words.drop 57).take 3 = ["ורב", "יהודה", "הוו"]) else
  if p = «joshua» then decide ((words.drop 73).take 1 = ["יהושע"]) else
  false

theorem textualCase (p : Bool) :
    (inPassage «rav-aha-b-yaakov» = true ∧
     inPassage «rav-chisda» = true ∧
     inPassage «rav-pappa» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «joshua» = true ∧
     (words.drop 16).take 3 = ["ליטול", "הימנו", "צרור"] ∧
     (words.drop 22).take 2 = ["ואפילו", "בשבת"]) ∧
    (mayTake p true = mayTake p false) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

theorem consequence (d l : Bool) :
    (inPassage «rav-aha-b-yaakov» = true ∧
     inPassage «rav-chisda» = true ∧
     inPassage «rav-pappa» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «joshua» = true ∧
     (words.drop 37).take 4 = ["עד", "שתרד", "רביעה", "שניה"] ∧
     (words.drop 46).take 4 = ["אפילו", "טל", "קשי", "לה:"]) ∧
    (mayWalk false d l = false ↔ l = true ∧ d = true) := by
  refine ⟨by decide, ?_⟩
  cases d <;> cases l <;> decide

end Talmud.PathsUntilSecondRain
