import VerifiedTalmud.Catalog
/-! 23b:1–2. The flags mark a feature that can serve as a mark and a count that all strings share. A common count identifies nothing. The flags mark that weight is a mark and that measure and number are of the same kind. Weight counts, so number does too. -/
namespace Talmud.CountAsDistinguishingMark
open Catalog

def paragraph1 : List String := ["ומחרוזות", "של", "דגים:", "אמאי", "להוי", "קשר", "סימן", "בקטרא", "דציידא", "דכולי", "עלמא", "הכי", "מקטרי", "ולהוי", "מנין", "סימן", "במנינא", "דשוין"]
def paragraph2 : List String := ["בעו", "מיניה", "מרב", "ששת", "[מנין]", "הוי", "סימן", "או", "לא", "הוי", "סימן", "אמר", "להו", "רב", "ששת", "תניתוה", "מצא", "[כלי", "כסף", "וכלי", "נחושת", "גסטרון", "של", "אבר", "וכל", "כלי", "מתכות", "הרי", "זה", "לא", "יחזיר", "עד", "שיתן", "אות", "או", "עד", "שיכוין", "משקלותיו", "ומדמשקל", "הוי", "סימן", "מדה", "ומנין", "נמי", "הוי", "סימן:"]

def words : List String := paragraph1 ++ paragraph2
abbrev identifies (isMarkKind countsEqual : Bool) := isMarkKind && !countsEqual
abbrev markByAnalogy (weightIsMark sameKind : Bool) := weightIsMark && sameKind

def inPassage (p : Person) : Bool :=
  if p = «rav-sheshet» then decide ((words.drop 29).take 4 = ["אמר", "להו", "רב", "ששת"]) else
  false

theorem textualCase (m : Bool) :
    (inPassage «rav-sheshet» = true ∧
     (words.drop 13).take 5 = ["ולהוי", "מנין", "סימן", "במנינא", "דשוין"]) ∧
    (identifies m true = false ∧ identifies true false = true) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

theorem consequence (w s : Bool) :
    (inPassage «rav-sheshet» = true ∧
     (words.drop 56).take 8 = ["ומדמשקל", "הוי", "סימן", "מדה", "ומנין", "נמי", "הוי", "סימן:"]) ∧
    (markByAnalogy w s = true ↔ w = true ∧ s = true) := by
  refine ⟨by decide, ?_⟩
  cases w <;> cases s <;> decide

end Talmud.CountAsDistinguishingMark
