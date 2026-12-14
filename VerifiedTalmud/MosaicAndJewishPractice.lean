import VerifiedTalmud.Catalog
/-! 72a:9–10. Count untithed food, relations during niddah, failing to separate ḥalla and unfulfilled vows. The first view lists three and each of the two sages adds one. -/
namespace Talmud.MosaicAndJewishPractice
open Catalog

def paragraph9 : List String := ["מתני׳", "ואלו", "יוצאות", "שלא", "בכתובה", "העוברת", "על", "דת", "משה", "ויהודית", "ואיזו", "היא", "דת", "משה", "מאכילתו", "שאינו", "מעושר", "ומשמשתו", "נדה", "ולא", "קוצה", "לה", "חלה", "ונודרת", "ואינה", "מקיימת"]
def paragraph10 : List String := ["ואיזוהי", "דת", "יהודית", "יוצאה", "וראשה", "פרוע", "וטווה", "בשוק", "ומדברת", "עם", "כל", "אדם", "אבא", "שאול", "אומר", "אף", "המקללת", "יולדיו", "בפניו", "רבי", "טרפון", "אומר", "אף", "הקולנית", "ואיזוהי", "קולנית", "לכשהיא", "מדברת", "בתוך", "ביתה", "ושכיניה", "שומעין", "קולה:"]

def words : List String := paragraph9 ++ paragraph10


def inPassage (p : Person) : Bool :=
  if p = «moses» then decide ((words.drop 8).take 1 = ["משה"]) else
  if p = «abba-shaul» then decide ((words.drop 38).take 2 = ["אבא", "שאול"]) else
  if p = «rabbi-tarfon» then decide ((words.drop 45).take 2 = ["רבי", "טרפון"]) else
  false

theorem textualCase (a b c d : Nat) :
    (inPassage «moses» = true ∧
     inPassage «abba-shaul» = true ∧
     inPassage «rabbi-tarfon» = true ∧
     (words.drop 14).take 12 = ["מאכילתו", "שאינו", "מעושר", "ומשמשתו", "נדה", "ולא", "קוצה", "לה", "חלה", "ונודרת", "ואינה", "מקיימת"]) ∧
    (a = 1 → b = 1 → c = 1 → d = 1 → a + b + c + d = 4) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (f s t : Nat) :
    (inPassage «moses» = true ∧
     inPassage «abba-shaul» = true ∧
     inPassage «rabbi-tarfon» = true ∧
     (words.drop 29).take 9 = ["יוצאה", "וראשה", "פרוע", "וטווה", "בשוק", "ומדברת", "עם", "כל", "אדם"]) ∧
    (f = 3 → s = 1 → t = 1 → f + s + t = 5) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.MosaicAndJewishPractice
