import VerifiedTalmud.Catalog
/-! 39b:17–19. A true flag denotes levirate marriage for the sake of the commandment, a false flag any other motive. He assigns the anonymous teaching to Abba Shaul. The model tests only the stated motive. -/
namespace Talmud.AbbaShaulIntentions
open Catalog

def paragraph17 : List String := ["דתניא", "אבא", "שאול", "אומר", "הכונס", "את", "יבמתו", "לשם", "נוי", "ולשום", "אישות", "ולשום", "דבר", "אחר", "כאילו", "פוגע", "בערוה", "וקרוב", "אני", "בעיני", "להיות", "הולד", "ממזר", "וחכמים", "אומרים", "(דברים", "כה,", "ה)", "יבמה", "יבא", "עליה", "מכל", "מקום"]
def paragraph18 : List String := ["מאן", "תנא", "להא", "דתנו", "רבנן", "יבמה", "יבא", "עליה", "מצוה", "שבתחלה", "היתה", "עליו", "בכלל", "היתר", "נאסרה", "וחזרה", "והותרה", "יכול", "תחזור", "להתירה", "הראשון", "ת\"ל", "יבמה", "יבא", "עליה", "מצוה"]
def paragraph19 : List String := ["מאן", "תנא", "אמר", "רבי", "יצחק", "בר", "אבדימי", "אבא", "שאול", "היא", "וה\"ק", "יבמה", "יבא", "עליה", "מצוה", "שבתחלה", "היתה", "עליו", "בכלל", "היתר", "רצה", "לשם", "נוי", "כונסה", "רצה", "לשום", "אישות", "כונסה"]

def words : List String := paragraph17 ++ paragraph18 ++ paragraph19
abbrev shaulAllows (forMitzva : Bool) := forMitzva
abbrev sagesAllow (_forMitzva : Bool) := true

def inPassage (p : Person) : Bool :=
  if p = «abba-shaul» then decide ((words.drop 1).take 2 = ["אבא", "שאול"]) else
  if p = «rav-yitzhak-b-avudimi» then decide ((words.drop 63).take 3 = ["יצחק", "בר", "אבדימי"]) else
  false

theorem textualCase (m : Bool) :
    (inPassage «abba-shaul» = true ∧
     inPassage «rav-yitzhak-b-avudimi» = true ∧
     (words.drop 7).take 10 = ["לשם", "נוי", "ולשום", "אישות", "ולשום", "דבר", "אחר", "כאילו", "פוגע", "בערוה"] ∧
     (words.drop 28).take 5 = ["יבמה", "יבא", "עליה", "מכל", "מקום"]) ∧
    (shaulAllows m ≠ sagesAllow m ↔ m = false) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

theorem consequence  :
    (inPassage «abba-shaul» = true ∧
     inPassage «rav-yitzhak-b-avudimi» = true ∧
     (words.drop 61).take 8 = ["אמר", "רבי", "יצחק", "בר", "אבדימי", "אבא", "שאול", "היא"]) ∧
    (shaulAllows true = true ∧ shaulAllows false = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.AbbaShaulIntentions
