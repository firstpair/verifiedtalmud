import VerifiedTalmud.Catalog
/-! 32a:6–8. First flag: the teruma is leaven on Passover; second: the view of Rabbi Yosei HaGelili, who permits benefit from it, so it has value. First flag: he ate intentionally; second: Rabbi Neḥunya ben HaKana treats a karet transgression like a capital one for exemption from payment. -/
namespace Talmud.LeavenedTerumaOnPassover
open Catalog

def paragraph6 : List String := ["תנן", "האוכל", "תרומת", "חמץ", "בפסח", "בשוגג", "משלם", "קרן", "וחומש", "אי", "אמרת", "בשלמא", "לפי", "מדה", "משלם", "שפיר", "אלא", "אי", "אמרת", "לפי", "דמים", "משלם", "חמץ", "בפסח", "בר", "דמים", "הוא", "אין", "הא", "מני", "ר'", "יוסי", "הגלילי", "היא", "דאמר", "חמץ", "בפסח", "מותר", "בהנאה"]
def paragraph7 : List String := ["אי", "הכי", "אימא", "סיפא", "במזיד", "פטור", "מן", "התשלומין", "ומדמי", "עצים", "אי", "ר'", "יוסי", "הגלילי", "אמאי", "פטור", "מן", "התשלומין", "ומדמי", "עצים"]
def paragraph8 : List String := ["סבר", "לה", "כר'", "נחוניא", "בן", "הקנה", "דתניא", "רבי", "נחוניא", "בן", "הקנה", "היה", "עושה", "את", "יום", "הכפורים", "כשבת", "לתשלומין", "וכו'"]

def words : List String := paragraph6 ++ paragraph7 ++ paragraph8
abbrev hasValue (leavenOnPassover yoseGelili : Bool) : Bool := !leavenOnPassover || yoseGelili
abbrev exemptFromPayment (intentional karetLikeDeath : Bool) : Bool := intentional && karetLikeDeath

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yose-hagelili» then decide ((words.drop 32).take 1 = ["הגלילי"]) else
  if p = «rabbi-nehunya-b-hakanah» then decide ((words.drop 64).take 1 = ["הקנה"]) else
  false

theorem textualCase (g : Bool) :
    (inPassage «rabbi-yose-hagelili» = true ∧
     inPassage «rabbi-nehunya-b-hakanah» = true ∧
     (words.drop 30).take 9 = ["ר'", "יוסי", "הגלילי", "היא", "דאמר", "חמץ", "בפסח", "מותר", "בהנאה"]) ∧
    (hasValue true true = true ∧ hasValue true false = false ∧ hasValue false g = true) := by
  refine ⟨by decide, ?_⟩
  cases g <;> decide

theorem consequence (k : Bool) :
    (inPassage «rabbi-yose-hagelili» = true ∧
     inPassage «rabbi-nehunya-b-hakanah» = true ∧
     (words.drop 70).take 7 = ["היה", "עושה", "את", "יום", "הכפורים", "כשבת", "לתשלומין"]) ∧
    (exemptFromPayment true true = true ∧ exemptFromPayment false k = false) := by
  refine ⟨by decide, ?_⟩
  cases k <;> decide

end Talmud.LeavenedTerumaOnPassover
