import VerifiedTalmud.Catalog
/-! 73b:3–4. The frog is as large as sixty houses; the snake swallows it and the raven swallows the snake. Rav Pappa bar Shmuel says he would not have believed it had he not been there. Sixty districts were destroyed, sixty ate from it and sixty salted its meat. -/
namespace Talmud.FrogFortAndStrandedFish
open Catalog

def paragraph3 : List String := ["ואמר", "רבה", "בר", "בר", "חנה", "לדידי", "חזיא", "לי", "ההיא", "אקרוקתא", "דהויא", "כי", "אקרא", "דהגרוניא", "ואקרא", "דהגרוניא", "כמה", "הויא", "שתין", "בתי", "אתא", "תנינא", "בלעה", "אתא", "פושקנצא", "ובלעה", "לתנינא", "וסליק", "יתיב", "באילנא", "תא", "חזי", "כמה", "נפיש", "חיליה", "דאילנא", "אמר", "רב", "פפא", "בר", "שמואל", "אי", "לא", "הואי", "התם", "לא", "הימני"]
def paragraph4 : List String := ["ואמר", "רבה", "בר", "בר", "חנה", "זימנא", "חדא", "הוה", "קא", "אזלינן", "בספינתא", "וחזינן", "ההוא", "כוורא", "דיתבא", "ליה", "אכלה", "טינא", "באוסייה", "ואדחוהו", "מיא", "ושדיוהו", "לגודא", "וחרוב", "מיניה", "שתין", "מחוזי", "ואכול", "מיניה", "שתין", "מחוזי", "ומלחו", "מיניה", "שתין", "מחוזי", "ומלאו", "מחד", "גלגלא", "דעיניה", "תלת", "מאה", "גרבי", "משחא", "וכי", "הדרן", "לבתר", "תריסר", "ירחי", "שתא", "חזינן", "דהוה", "קא", "מנסרי", "מגרמי", "מטללתא", "ויתבי", "למבנינהו", "הנך", "מחוזי"]

def words : List String := paragraph3 ++ paragraph4
abbrev ravenCarries (frogHouses : Nat) (snakeSwallowed ravenSwallowed : Bool) : Nat := if snakeSwallowed && ravenSwallowed then frogHouses else 0
abbrev districts (destroyed ate salted : Nat) : Nat := destroyed + ate + salted

def inPassage (p : Person) : Bool :=
  if p = «rabbah-bar-bar-chanah» then decide ((words.drop 4).take 1 = ["חנה"]) else
  if p = «rav-pappa-b-shmuel» then decide ((words.drop 40).take 1 = ["שמואל"]) else
  false

theorem textualCase (s r : Bool) :
    (inPassage «rabbah-bar-bar-chanah» = true ∧
     inPassage «rav-pappa-b-shmuel» = true ∧
     (words.drop 14).take 6 = ["ואקרא", "דהגרוניא", "כמה", "הויא", "שתין", "בתי"]) ∧
    (ravenCarries 60 s r = 60 ↔ (s = true ∧ r = true)) := by
  refine ⟨by decide, ?_⟩
  cases s <;> cases r <;> decide

theorem consequence  :
    (inPassage «rabbah-bar-bar-chanah» = true ∧
     inPassage «rav-pappa-b-shmuel» = true ∧
     (words.drop 70).take 4 = ["וחרוב", "מיניה", "שתין", "מחוזי"]) ∧
    (districts 60 60 60 = 180) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.FrogFortAndStrandedFish
