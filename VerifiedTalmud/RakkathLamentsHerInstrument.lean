import VerifiedTalmud.Catalog
/-! 6a:2–4. The flags mark that the lament speaks of Rakkath and that it is said in Tiberias. Both hold for the laments said there over the great of Babylonia. The flags mark that he was born in Shinar and that he was raised in the land of Israel. Rakkath mourns the sage whom the land of the deer raised, whatever his birthplace. -/
namespace Talmud.RakkathLamentsHerInstrument
open Catalog

def paragraph2 : List String := ["אמר", "רבא", "מי", "איכא", "למאן", "דאמר", "רקת", "לאו", "טבריא", "היא", "והא", "כי", "שכיב", "איניש", "הכא", "התם", "ספדי", "ליה", "הכי", "גדול", "הוא", "בששך", "ושם", "לו", "ברקת", "וכי", "מסקי", "ארונא", "להתם", "ספדי", "ליה", "הכי", "אוהבי", "שרידים", "יושבי", "רקת", "צאו", "וקבלו", "הרוגי", "עומק"]
def paragraph3 : List String := ["כי", "נח", "נפשיה", "דרבי", "זירא", "פתח", "עליה", "ההוא", "ספדנא", "ארץ", "שנער", "הרה", "וילדה", "ארץ", "צבי", "גידלה", "שעשועיה", "אוי", "נא", "לה", "אמרה", "רקת", "כי", "אבדה", "כלי", "חמדתה"]
def paragraph4 : List String := ["אלא", "אמר", "(רבה)", "חמת", "זו", "חמי", "גרר", "רקת", "זו", "טבריא", "כינרת", "זו", "גינוסר", "ולמה", "נקרא", "שמה", "רקת", "שאפילו", "ריקנין", "שבה", "מלאין", "מצות", "כרמון", "רבי", "ירמיה", "אמר", "רקת", "שמה", "ולמה", "נקרא", "שמה", "טבריא", "שיושבת", "בטבורה", "של", "ארץ", "ישראל", "(רבא)", "אמר", "רקת", "שמה", "ולמה", "נקרא", "שמה", "טבריא", "שטובה", "ראייתה"]

def words : List String := paragraph2 ++ paragraph3 ++ paragraph4
abbrev rakkathIsTiberias (lamentNamesRakkath lamentInTiberias : Bool) : Bool := lamentNamesRakkath && lamentInTiberias
abbrev laments (bornInShinar raisedInIsrael : Bool) : Bool := raisedInIsrael

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 0).take 4 = ["אמר", "רבא", "מי", "איכא"]) else
  if p = «rav-zera» then decide ((words.drop 40).take 5 = ["כי", "נח", "נפשיה", "דרבי", "זירא"]) else
  if p = «rabbi-yirmeyah» then decide ((words.drop 89).take 5 = ["רבי", "ירמיה", "אמר", "רקת", "שמה"]) else
  false

theorem textualCase (r : Bool) :
    (inPassage «rava» = true ∧
     inPassage «rav-zera» = true ∧
     inPassage «rabbi-yirmeyah» = true ∧
     (words.drop 19).take 6 = ["גדול", "הוא", "בששך", "ושם", "לו", "ברקת"]) ∧
    (rakkathIsTiberias true true = true ∧ rakkathIsTiberias r false = false) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

theorem consequence (b : Bool) :
    (inPassage «rava» = true ∧
     inPassage «rav-zera» = true ∧
     inPassage «rabbi-yirmeyah» = true ∧
     (words.drop 57).take 5 = ["אוי", "נא", "לה", "אמרה", "רקת"]) ∧
    (laments b true = true ∧ laments true false = false) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

end Talmud.RakkathLamentsHerInstrument
