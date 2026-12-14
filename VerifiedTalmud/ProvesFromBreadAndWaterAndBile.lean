import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 92b:2–4. The flags mark morning bread with salt and a jug of water; with both, “I will remove sickness” follows. The letters of mahala, mem, het, lamed and he, have the value 40, 8, 30 and 5, the eighty-three illnesses of bile. -/
namespace Talmud.ProvesFromBreadAndWaterAndBile
open Catalog

def paragraph2 : List String := ["א\"ל", "רבא", "לרבה", "בר", "מרי", "מנא", "הא", "מילתא", "דאמור", "רבנן", "השכם", "ואכול", "בקיץ", "מפני", "החמה", "ובחורף", "מפני", "הצינה", "ואמרי", "אינשי", "שיתין", "רהוטי", "רהוט", "ולא", "מטו", "לגברא", "דמצפרא", "כרך", "דכתיב", "(ישעיהו", "מט,", "י)", "לא", "ירעבו", "ולא", "יצמאו", "ולא", "יכם", "שרב", "ושמש"]
def paragraph3 : List String := ["א\"ל", "את", "אמרת", "מהתם", "ואנא", "אמינא", "מהכא", "(שמות", "כג,", "כה)", "ועבדתם", "את", "ה'", "אלהיכם", "זו", "קרית", "שמע", "ותפלה", "וברך", "[את]", "לחמך", "ואת", "מימיך", "זו", "פת", "במלח", "וקיתון", "של", "מים", "מכאן", "ואילך", "והסירותי", "מחלה", "מקרבך"]
def paragraph4 : List String := ["ותניא", "מחלה", "זו", "מרה", "ולמה", "נקרא", "שמה", "מחלה", "ששמונים", "ושלשה", "חלאין", "יש", "בה", "מחלה", "בגימטריא", "הכי", "הוו", "וכולן", "פת", "במלח", "שחרית", "וקיתון", "של", "מים", "מבטלן"]

def words : List String := paragraph2 ++ paragraph3 ++ paragraph4
abbrev illnessRemoved (breadWithSalt jugOfWater : Bool) := breadWithSalt && jugOfWater
abbrev mahalaValue : Nat := 40 + 8 + 30 + 5

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 1).take 1 = ["רבא"]) else
  if p = «rabbah-b-mari» then decide ((words.drop 2).take 3 = ["לרבה", "בר", "מרי"]) else
  false

theorem textualCase (w : Bool) :
    (inPassage «rava» = true ∧
     inPassage «rabbah-b-mari» = true ∧
     (words.drop 63).take 6 = ["זו", "פת", "במלח", "וקיתון", "של", "מים"]) ∧
    (illnessRemoved true true = true ∧ illnessRemoved false w = false) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

theorem consequence (n : Nat) :
    (inPassage «rava» = true ∧
     inPassage «rabbah-b-mari» = true ∧
     (words.drop 82).take 5 = ["ששמונים", "ושלשה", "חלאין", "יש", "בה"]) ∧
    (mahalaValue + n = 83 + n) := by
  refine ⟨by decide, ?_⟩
  unfold mahalaValue
  omega

end Talmud.ProvesFromBreadAndWaterAndBile
