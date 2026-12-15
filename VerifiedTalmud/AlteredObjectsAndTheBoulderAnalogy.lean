import VerifiedTalmud.Catalog
/-! 46a:10–14. Count a blemish or withering as a change. Fix the other example as unchanged and compare the two possible positions. Fix the absence of human work. The textual block models the final dissenting argument. -/
namespace Talmud.AlteredObjectsAndTheBoulderAnalogy
open Catalog

def paragraph10 : List String := ["וחזר", "הדין", "לא", "ראי", "זה", "כראי", "זה", "ולא", "ראי", "זה", "כראי", "זה", "הצד", "השוה", "שבהן", "שאין", "בהן", "תפיסת", "ידי", "אדם", "ומותר", "אף", "כל", "שאין", "בהן", "תפיסת", "ידי", "אדם", "ומותר"]
def paragraph11 : List String := ["מה", "להצד", "השוה", "שבהן", "שכן", "לא", "נשתנו", "מברייתן"]
def paragraph12 : List String := ["אלא", "אתיא", "מבהמה", "בעלת", "מום", "ומהר"]
def paragraph13 : List String := ["ואי", "נמי", "מבהמה", "תמה", "ומאילן", "יבש"]
def paragraph14 : List String := ["ומאן", "דאסר", "להכי", "כתיב", "שקץ", "תשקצנו", "ותעב", "תתעבנו", "דאע\"ג", "דאתיא", "מדינא", "להיתרא", "לא", "תתיא"]

def words : List String := paragraph10 ++ paragraph11 ++ paragraph12 ++ paragraph13 ++ paragraph14
abbrev unchangedObjection (firstChanged secondChanged : Bool) := !firstChanged && !secondChanged
abbrev analogyAvailable (humanWork objection textualBlock : Bool) := !humanWork && !objection && !textualBlock

theorem textualCase (c : Bool) :
    ((words.drop 33).take 4 = ["שכן", "לא", "נשתנו", "מברייתן"] ∧
     (words.drop 39).take 4 = ["מבהמה", "בעלת", "מום", "ומהר"] ∧
     (words.drop 45).take 4 = ["מבהמה", "תמה", "ומאילן", "יבש"]) ∧
    (unchangedObjection c false = unchangedObjection false c ∧ (unchangedObjection c false = false ↔ c = true)) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

theorem consequence (o : Bool) :
    ((words.drop 15).take 6 = ["שאין", "בהן", "תפיסת", "ידי", "אדם", "ומותר"] ∧
     (words.drop 57).take 6 = ["דאע\"ג", "דאתיא", "מדינא", "להיתרא", "לא", "תתיא"]) ∧
    (analogyAvailable false o false ≠ analogyAvailable false o true ↔ o = false) := by
  refine ⟨by decide, ?_⟩
  cases o <;> decide

end Talmud.AlteredObjectsAndTheBoulderAnalogy
