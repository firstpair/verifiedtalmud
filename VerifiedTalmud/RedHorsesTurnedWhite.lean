import VerifiedTalmud.Catalog
/-! 93a:4–5. The first flag marks the intent to turn the world to night and blood, the second that God looked upon the righteous. He was placated, and the red horses became white; Rav Pappa infers that a white horse is a good sign in a dream. -/
namespace Talmud.RedHorsesTurnedWhite
open Catalog

def paragraph4 : List String := ["אמר", "רבי", "יוחנן", "מאי", "דכתיב", "(זכריה", "א,", "ח)", "ראיתי", "הלילה", "והנה", "איש", "רוכב", "על", "סוס", "אדום", "והוא", "עומד", "בין", "ההדסים", "אשר", "במצולה", "[וגו']", "מאי", "ראיתי", "הלילה", "ביקש", "הקב\"ה", "להפוך", "את", "כל", "העולם", "כולו", "ללילה", "והנה", "איש", "רוכב", "אין", "איש", "אלא", "הקב\"ה", "שנאמר", "(שמות", "טו,", "ג)", "ה'", "איש", "מלחמה", "ה'", "שמו", "על", "סוס", "אדום", "ביקש", "הקב\"ה", "להפוך", "את", "העולם", "כולו", "לדם"]
def paragraph5 : List String := ["כיון", "שנסתכל", "בחנניה", "מישאל", "ועזריה", "נתקררה", "דעתו", "שנאמר", "(זכריה", "א,", "ח)", "והוא", "עומד", "בין", "ההדסים", "אשר", "במצולה", "ואין", "הדסים", "אלא", "צדיקים", "שנאמר", "(אסתר", "ב,", "ז)", "ויהי", "אומן", "את", "הדסה", "ואין", "מצולה", "אלא", "בבל", "שנאמר", "(ישעיהו", "מד,", "כז)", "האומר", "לצולה", "חרבי", "ונהרותיך", "אוביש", "מיד", "מלאים", "רוגז", "נעשים", "שרוקים", "ואדומים", "נעשו", "לבנים", "אמר", "רב", "פפא", "שמע", "מינה", "סוסיא", "חיורא", "מעלי", "לחלמא:"]

def words : List String := paragraph4 ++ paragraph5
abbrev worldTurned (intended sawRighteous : Bool) := intended && !sawRighteous

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 0).take 3 = ["אמר", "רבי", "יוחנן"]) else
  if p = «chananiah-mishael-and-azariah» then decide ((words.drop 62).take 3 = ["בחנניה", "מישאל", "ועזריה"]) else
  if p = «rav-pappa» then decide ((words.drop 110).take 3 = ["אמר", "רב", "פפא"]) else
  false

theorem textualCase (i : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «chananiah-mishael-and-azariah» = true ∧
     inPassage «rav-pappa» = true ∧
     (words.drop 28).take 6 = ["להפוך", "את", "כל", "העולם", "כולו", "ללילה"]) ∧
    (worldTurned i false = i) := by
  refine ⟨by decide, ?_⟩
  cases i <;> decide

theorem consequence (i : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «chananiah-mishael-and-azariah» = true ∧
     inPassage «rav-pappa» = true ∧
     (words.drop 65).take 2 = ["נתקררה", "דעתו"]) ∧
    (worldTurned i true = false) := by
  refine ⟨by decide, ?_⟩
  cases i <;> decide

end Talmud.RedHorsesTurnedWhite
