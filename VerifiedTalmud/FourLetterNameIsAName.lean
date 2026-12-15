import VerifiedTalmud.Catalog
/-! 60a:9–10. The first flag marks the four-letter name, the second a substitute word. Blessing with the four-letter name is itself blessing with the Name. The witnesses repeat the curse with a substitute word, and a substitute is not the Name; the mishna teaches that even so the four-letter name, not only the great name, makes him liable. -/
namespace Talmud.FourLetterNameIsAName
open Catalog

def paragraph9 : List String := ["איכא", "דאמרי", "אמר", "רב", "אחא", "בר", "יעקב", "ש\"מ", "שם", "בן", "ארבע", "אותיות", "נמי", "שם", "הוא"]
def paragraph10 : List String := ["פשיטא", "יכה", "יוסי", "את", "יוסי", "תנן", "מהו", "דתימא", "עד", "דאיכא", "שם", "רבה", "ומילתא", "בעלמא", "הוא", "דנקט", "קמ\"ל:"]

def words : List String := paragraph9 ++ paragraph10
abbrev countsAsName (fourLetter substitute : Bool) : Bool := fourLetter && !substitute

def inPassage (p : Person) : Bool :=
  if p = «rav-aha-b-yaakov» then decide ((words.drop 2).take 5 = ["אמר", "רב", "אחא", "בר", "יעקב"]) else
  false

theorem textualCase  :
    (inPassage «rav-aha-b-yaakov» = true ∧
     (words.drop 8).take 7 = ["שם", "בן", "ארבע", "אותיות", "נמי", "שם", "הוא"]) ∧
    (countsAsName true false = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (f : Bool) :
    (inPassage «rav-aha-b-yaakov» = true ∧
     (words.drop 16).take 4 = ["יכה", "יוסי", "את", "יוסי"]) ∧
    (countsAsName f true = false) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

end Talmud.FourLetterNameIsAName
