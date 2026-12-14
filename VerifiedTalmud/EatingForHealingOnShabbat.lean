import VerifiedTalmud.Catalog
/-! 38a:10–11. The first flag marks a drink taken for healing and the second an intention to eat or drink. Healing without that intention is not permitted on Shabbat. The man intends to eat, and the healing comes of itself, so the food is permitted whatever its healing effect. -/
namespace Talmud.EatingForHealingOnShabbat
open Catalog

def paragraph10 : List String := ["מתיב", "רב", "יוסף", "ושוין", "שבוחשין", "את", "השתות", "בשבת", "ושותין", "זיתום", "המצרי", "ואי", "ס\"ד", "לרפואה", "קא", "מכוין", "רפואה", "בשבת", "מי", "שרי"]
def paragraph11 : List String := ["א\"ל", "אביי", "ואת", "לא", "תסברא", "והא", "תנן", "כל", "האוכלין", "אוכל", "אדם", "לרפואה", "בשבת", "וכל", "המשקין", "שותה", "אלא", "מה", "אית", "לך", "למימר", "גברא", "לאכילה", "קא", "מכוין", "ה\"נ", "גברא", "לאכילה", "קא", "מכוין"]

def words : List String := paragraph10 ++ paragraph11
abbrev permittedOnShabbat (forHealing eatingIntent : Bool) := !forHealing || eatingIntent

def inPassage (p : Person) : Bool :=
  if p = «rav-yosef-b-chiyya» then decide ((words.drop 0).take 3 = ["מתיב", "רב", "יוסף"]) else
  if p = «abaye» then decide ((words.drop 20).take 3 = ["א\"ל", "אביי", "ואת"]) else
  false

theorem textualCase (e : Bool) :
    (inPassage «rav-yosef-b-chiyya» = true ∧
     inPassage «abaye» = true ∧
     (words.drop 16).take 4 = ["רפואה", "בשבת", "מי", "שרי"]) ∧
    (permittedOnShabbat true e = e) := by
  refine ⟨by decide, ?_⟩
  cases e <;> decide

theorem consequence (h e : Bool) :
    (inPassage «rav-yosef-b-chiyya» = true ∧
     inPassage «abaye» = true ∧
     (words.drop 41).take 4 = ["גברא", "לאכילה", "קא", "מכוין"]) ∧
    (permittedOnShabbat h true = true ∧ permittedOnShabbat false e = true) := by
  refine ⟨by decide, ?_⟩
  cases h <;> cases e <;> decide

end Talmud.EatingForHealingOnShabbat
