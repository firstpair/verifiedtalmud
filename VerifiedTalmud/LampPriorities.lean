import VerifiedTalmud.Catalog
/-! 23b:3–4. Give each duty a rank, with a higher number taking precedence. Rava states the two outer comparisons and resolves the middle one. Count each practice as zero or one. The total of four is reached only when every practice is kept. -/
namespace Talmud.LampPriorities
open Catalog

def paragraph3 : List String := ["אמר", "רבא", "פשיטא", "לי", "נר", "ביתו", "ונר", "חנוכה", "נר", "ביתו", "עדיף", "משום", "שלום", "ביתו", "נר", "ביתו", "וקידוש", "היום", "נר", "ביתו", "עדיף", "משום", "שלום", "ביתו", "בעי", "רבא", "נר", "חנוכה", "וקידוש", "היום", "מהו", "קידוש", "היום", "עדיף", "דתדיר", "או", "דילמא", "נר", "חנוכה", "עדיף", "משום", "פרסומי", "ניסא", "בתר", "דאבעיא", "הדר", "פשטה", "נר", "חנוכה", "עדיף", "משום", "פרסומי", "ניסא:"]
def paragraph4 : List String := ["אמר", "רב", "הונא", "הרגיל", "בנר", "הויין", "ליה", "בנים", "תלמידי", "חכמים", "הזהיר", "במזוזה", "זוכה", "לדירה", "נאה", "הזהיר", "בציצית", "זוכה", "לטלית", "נאה", "הזהיר", "בקידוש", "היום", "זוכה", "וממלא", "גרבי", "יין", "רב", "הונא", "הוה", "רגיל", "דהוה", "חליף", "ותני", "אפתחא", "דרבי", "אבין", "נגרא", "חזא", "דהוה", "רגיל", "בשרגי", "טובא", "אמר", "תרי", "גברי", "רברבי", "נפקי", "מהכא", "נפקי", "מינייהו", "רב", "אידי", "בר", "אבין", "ורב", "חייא", "בר", "אבין", "רב", "חסדא", "הוה", "רגיל", "דהוה", "חליף", "ותני", "אפיתחא", "דבי", "נשא", "דרב", "שיזבי", "חזא", "דהוה", "רגיל", "בשרגי", "טובא", "אמר", "גברא", "רבא", "נפק", "מהכא", "נפק", "מינייהו", "רב", "שיזבי"]

def words : List String := paragraph3 ++ paragraph4


def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 0).take 2 = ["אמר", "רבא"]) else
  if p = «rav-huna» then decide ((words.drop 55).take 1 = ["הונא"]) else
  if p = «rav-chisda» then decide ((words.drop 113).take 1 = ["חסדא"]) else
  false

theorem textualCase (k h b : Nat) :
    (inPassage «rava» = true ∧
     inPassage «rav-huna» = true ∧
     inPassage «rav-chisda» = true ∧
     (words.drop 4).take 7 = ["נר", "ביתו", "ונר", "חנוכה", "נר", "ביתו", "עדיף"] ∧
     (words.drop 37).take 6 = ["נר", "חנוכה", "עדיף", "משום", "פרסומי", "ניסא"]) ∧
    (k < h → h < b → k < b) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (a b c d : Nat) :
    (inPassage «rava» = true ∧
     inPassage «rav-huna» = true ∧
     inPassage «rav-chisda» = true ∧
     (words.drop 56).take 2 = ["הרגיל", "בנר"] ∧
     (words.drop 63).take 2 = ["הזהיר", "במזוזה"] ∧
     (words.drop 68).take 2 = ["הזהיר", "בציצית"] ∧
     (words.drop 73).take 3 = ["הזהיר", "בקידוש", "היום"]) ∧
    (a ≤ 1 → b ≤ 1 → c ≤ 1 → d ≤ 1 → a + b + c + d = 4 → a = 1 ∧ d = 1) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.LampPriorities
