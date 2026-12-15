import VerifiedTalmud.Catalog
/-! 8b:4–7. Compare the two full source paragraphs containing Rav Hisda’s shade criterion. Apply the common explanation to either list. The first flag represents all other roofing requirements. -/
namespace Talmud.ShadeAcrossBothBoothLists
open Catalog

def paragraph4 : List String := ["תנו", "רבנן", "גנב\"ך", "סוכת", "גוים", "סוכת", "נשים", "סוכת", "בהמה", "סוכת", "כותים", "סוכה", "מכל", "מקום", "כשרה", "ובלבד", "שתהא", "מסוככת", "כהלכתה"]
def paragraph5 : List String := ["מאי", "כהלכתה", "אמר", "רב", "חסדא", "והוא", "שעשאה", "לצל", "סוכה"]
def paragraph6 : List String := ["מכל", "מקום", "לאתויי", "מאי", "לאתויי", "סוכת", "רקב\"ש", "דתנו", "רבנן", "סוכת", "רקב\"ש", "סוכת", "רועים", "סוכת", "קייצים", "סוכת", "בורגנין", "סוכת", "שומרי", "פירות", "סוכה", "מכל", "מקום", "כשרה", "ובלבד", "שתהא", "מסוככת", "כהלכתה"]
def paragraph7 : List String := ["מאי", "כהלכתה", "אמר", "רב", "חסדא", "והוא", "שעשאה", "לצל", "סוכה"]

def words : List String := paragraph4 ++ paragraph5 ++ paragraph6 ++ paragraph7
abbrev qualifies (roof shade : Bool) := roof && shade

def inPassage (p : Person) : Bool :=
  if p = «rav-chisda» then decide ((words.drop 22).take 2 = ["רב", "חסדא"]) else
  false

theorem textualCase  :
    (inPassage «rav-chisda» = true ∧
     (words.drop 3).take 8 = ["סוכת", "גוים", "סוכת", "נשים", "סוכת", "בהמה", "סוכת", "כותים"] ∧
     (words.drop 21).take 7 = ["אמר", "רב", "חסדא", "והוא", "שעשאה", "לצל", "סוכה"] ∧
     (words.drop 39).take 9 = ["סוכת", "רועים", "סוכת", "קייצים", "סוכת", "בורגנין", "סוכת", "שומרי", "פירות"]) ∧
    (paragraph5 = paragraph7) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (r : Bool) :
    (inPassage «rav-chisda» = true ∧
     (words.drop 11).take 8 = ["סוכה", "מכל", "מקום", "כשרה", "ובלבד", "שתהא", "מסוככת", "כהלכתה"] ∧
     (words.drop 21).take 7 = ["אמר", "רב", "חסדא", "והוא", "שעשאה", "לצל", "סוכה"]) ∧
    (qualifies r false = false) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

end Talmud.ShadeAcrossBothBoothLists
