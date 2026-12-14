import VerifiedTalmud.Catalog
/-! 36b:9–10. The flags mark nightfall and the purpose of guarding them. The frontplate has one mention and tefillin have more. -/
namespace Talmud.TefillinConstantTouch
open Catalog

def paragraph9 : List String := ["ואמר", "רבי", "אלעזר", "ואם", "לשמרן", "מותר", "ואמר", "רבינא", "הוה", "יתיבנא", "קמיה", "דרב", "אשי", "וחשך", "והניח", "תפילין", "ואמרי", "ליה", "לשמרן", "קא", "בעי", "להו", "מר", "ואמר", "לי", "אין", "וחזיתיה", "לדעתיה", "דלאו", "לשמרן", "הוא", "בעי", "קסבר", "הלכה", "ואין", "מורין", "כן"]
def paragraph10 : List String := ["אמר", "רבה", "בר", "רב", "הונא", "חייב", "אדם", "למשמש", "בתפילין", "בכל", "שעה", "קל", "וחומר", "מציץ", "ומה", "ציץ", "שאין", "בו", "אלא", "אזכרה", "אחת", "אמרה", "תורה", "והיה", "על", "מצחו", "תמיד", "שלא", "תסיח", "דעתו", "ממנו", "תפילין", "שיש", "בהן", "אזכרות", "הרבה", "על", "אחת", "כמה", "וכמה"]

def words : List String := paragraph9 ++ paragraph10
abbrev mayDon (night guard : Bool) := !night || guard

def inPassage (p : Person) : Bool :=
  if p = «rav-ashi» then decide ((words.drop 12).take 1 = ["אשי"]) else
  if p = «rabbah-b-rav-huna» then decide ((words.drop 38).take 4 = ["רבה", "בר", "רב", "הונא"]) else
  false

theorem textualCase (g : Bool) :
    (inPassage «rav-ashi» = true ∧
     inPassage «rabbah-b-rav-huna» = true ∧
     (words.drop 3).take 3 = ["ואם", "לשמרן", "מותר"]) ∧
    (mayDon true g = true ↔ g = true) := by
  refine ⟨by decide, ?_⟩
  cases g <;> decide

theorem consequence (z t : Nat) :
    (inPassage «rav-ashi» = true ∧
     inPassage «rabbah-b-rav-huna» = true ∧
     (words.drop 52).take 6 = ["ציץ", "שאין", "בו", "אלא", "אזכרה", "אחת"] ∧
     (words.drop 68).take 5 = ["תפילין", "שיש", "בהן", "אזכרות", "הרבה"]) ∧
    (z = 1 → z < t → 1 < t) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.TefillinConstantTouch
