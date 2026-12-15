import VerifiedTalmud.Catalog
/-! 12b:21–22. For an uncertain firstborn donkey, designation of a lamb and retention of that lamb by the owner are compatible. A comparison confined to redemption is admitted. Extending it to benefit exceeds the stated scope. -/
namespace Talmud.DoubtfulDonkeyAndTheRetainedLamb
open Catalog

def paragraph21 : List String := ["ועוד", "תניא", "מודה", "ר'", "אליעזר", "בישראל", "שיש", "לו", "ספק", "פטר", "חמור", "בתוך", "ביתו", "שמפריש", "טלה", "עליו", "והוא", "שלו"]
def paragraph22 : List String := ["אלא", "אמר", "רבא", "אמר", "קרא", "אך", "פדה", "תפדה", "לפדייה", "הקשיתיו", "ולא", "לדבר", "אחר"]

def words : List String := paragraph21 ++ paragraph22
abbrev lamb := (true,true)
abbrev compared (redemption benefit : Bool) := (redemption && !benefit)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-eliezer-b-hyrcanus» then decide ((words.drop 3).take 2 = ["ר'", "אליעזר"]) else
  if p = «rava» then decide ((words.drop 20).take 1 = ["רבא"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     inPassage «rava» = true ∧
     (words.drop 8).take 10 = ["ספק", "פטר", "חמור", "בתוך", "ביתו", "שמפריש", "טלה", "עליו", "והוא", "שלו"]) ∧
    (lamb.1 = true ∧ lamb.2 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (r : Bool) :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     inPassage «rava» = true ∧
     (words.drop 26).take 5 = ["לפדייה", "הקשיתיו", "ולא", "לדבר", "אחר"]) ∧
    (compared true false = true ∧ compared r true = false) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

end Talmud.DoubtfulDonkeyAndTheRetainedLamb
