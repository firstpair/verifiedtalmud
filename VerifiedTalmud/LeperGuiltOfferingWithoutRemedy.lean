import VerifiedTalmud.Catalog
/-! 61b:4–5. The flags mark a guilt offering slaughtered with the wrong intent and Rav Ḥisda’s reading. The baraita supports Rabbi Yoḥanan, but Rav Ḥisda reads “requires” as “requires and has no remedy”. The flags mark a bald nazirite and Beit Shammai’s view. When Beit Shammai say he “requires” a razor, Rabbi Avina explains it means he has no remedy. -/
namespace Talmud.LeperGuiltOfferingWithoutRemedy
open Catalog

def paragraph4 : List String := ["תניא", "כוותיה", "דרבי", "יוחנן", "אשם", "מצורע", "ששחטו", "שלא", "לשמו", "או", "שלא", "נתן", "מדמו", "לגבי", "בהונות", "הרי", "זה", "עולה", "לגבי", "מזבח", "וטעון", "נסכים", "וצריך", "אשם", "אחר", "להכשירו", "ורב", "חסדא", "אמר", "לך", "מאי", "צריך", "צריך", "ואין", "לו", "תקנה"]
def paragraph5 : List String := ["ותני", "תנא", "צריך", "ואין", "לו", "תקנה", "אין", "והתניא", "נזיר", "ממורט", "ב\"ש", "אומרים", "צריך", "העברת", "תער", "וב\"ה", "אומרים", "אין", "צריך", "העברת", "תער", "וא\"ר", "אבינא", "כשאומרים", "בית", "שמאי", "צריך", "צריך", "ואין", "לו", "תקנה"]

def words : List String := paragraph4 ++ paragraph5
abbrev remedy (wrongIntent hisdaReading : Bool) : Bool := wrongIntent && !hisdaReading
abbrev noRemedy (bald shammaiView : Bool) : Bool := bald && shammaiView

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 3).take 1 = ["יוחנן"]) else
  if p = «rav-chisda» then decide ((words.drop 27).take 1 = ["חסדא"]) else
  if p = «rabbi-avina» then decide ((words.drop 58).take 1 = ["אבינא"]) else
  false

theorem textualCase (w : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rav-chisda» = true ∧
     inPassage «rabbi-avina» = true ∧
     (words.drop 22).take 4 = ["וצריך", "אשם", "אחר", "להכשירו"]) ∧
    (remedy w true = false) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

theorem consequence (b s : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rav-chisda» = true ∧
     inPassage «rabbi-avina» = true ∧
     (words.drop 59).take 8 = ["כשאומרים", "בית", "שמאי", "צריך", "צריך", "ואין", "לו", "תקנה"]) ∧
    (noRemedy b s = true → s = true) := by
  refine ⟨by decide, ?_⟩
  cases b <;> cases s <;> decide

end Talmud.LeperGuiltOfferingWithoutRemedy
