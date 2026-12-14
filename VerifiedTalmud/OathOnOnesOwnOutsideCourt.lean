import VerifiedTalmud.Catalog
/-! 31b:1–3. By an a fortiori argument from an oath administered by others; flags: administered by others, taken in court. No: it suffices for the conclusion to be like its source, which applies only in court. -/
namespace Talmud.OathOnOnesOwnOutsideCourt
open Catalog

def paragraph1 : List String := ["אמר", "להו", "רב", "פפא", "אי", "מפקדון", "גמרי", "לה", "רבנן", "דכולי", "עלמא", "לא", "פליגי", "דדון", "מינה", "ומינה"]
def paragraph2 : List String := ["אלא", "היינו", "טעמא", "דרבנן", "דמייתו", "לה", "בקל", "וחומר", "ומה", "מפי", "אחרים", "חייב", "מפי", "עצמו", "לא", "כל", "שכן"]
def paragraph3 : List String := ["ומדמייתו", "לה", "מקל", "וחומר", "דיו", "לבא", "מן", "הדין", "להיות", "כנדון", "מה", "מושבע", "מפי", "אחרים", "בב\"ד", "אין", "שלא", "בב\"ד", "לא", "אף", "מושבע", "מפי", "עצמו", "בפני", "ב\"ד", "אין", "שלא", "בפני", "ב\"ד", "לא"]

def words : List String := paragraph1 ++ paragraph2 ++ paragraph3
abbrev liableOath (byOthers inCourt : Bool) : Bool := inCourt

def inPassage (p : Person) : Bool :=
  if p = «rav-pappa» then decide ((words.drop 0).take 4 = ["אמר", "להו", "רב", "פפא"]) else
  false

theorem textualCase (b : Bool) :
    (inPassage «rav-pappa» = true ∧
     (words.drop 24).take 9 = ["ומה", "מפי", "אחרים", "חייב", "מפי", "עצמו", "לא", "כל", "שכן"]) ∧
    (liableOath b true = true) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

theorem consequence (b : Bool) :
    (inPassage «rav-pappa» = true ∧
     (words.drop 52).take 11 = ["אף", "מושבע", "מפי", "עצמו", "בפני", "ב\"ד", "אין", "שלא", "בפני", "ב\"ד", "לא"]) ∧
    (liableOath b false = false) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

end Talmud.OathOnOnesOwnOutsideCourt
