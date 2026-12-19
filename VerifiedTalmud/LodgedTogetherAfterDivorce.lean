import VerifiedTalmud.Catalog
/-! 81a:16–18. Second get. Not familiar. -/
namespace Talmud.LodgedTogetherAfterDivorce
open Catalog

def paragraph16 : List String := ["מתני׳", "המגרש", "את", "אשתו", "ולנה", "עמו", "בפונדקי", "ב\"ש", "אומרים", "אינה", "צריכה", "הימנו", "גט", "שני", "ובה\"א", "צריכה", "הימנו", "גט", "שני"]
def paragraph17 : List String := ["אימתי", "בזמן", "שנתגרשה", "מן", "הנשואין", "ומודים", "בנתגרשה", "מן", "האירוסין", "שאינה", "צריכה", "הימנו", "גט", "שני", "מפני", "שאין", "לבו", "גס", "בה:"]
def paragraph18 : List String := ["גמ׳", "אמר", "רבה", "בר", "בר", "חנה", "א\"ר", "יוחנן", "מחלוקת", "בשראוה", "שנבעלה"]

def words : List String := paragraph16 ++ paragraph17 ++ paragraph18
abbrev secondGet5074 (married : Bool) : Bool := married

def inPassage (p : Person) : Bool :=
  if p = «rabbah-bar-bar-chanah» then decide ((words.drop 39).take 5 = ["אמר", "רבה", "בר", "בר", "חנה"]) else
  false

theorem textualCase  :
    (inPassage «rabbah-bar-bar-chanah» = true ∧
     (words.drop 14).take 5 = ["ובה\"א", "צריכה", "הימנו", "גט", "שני"]) ∧
    (secondGet5074 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbah-bar-bar-chanah» = true ∧
     (words.drop 33).take 5 = ["מפני", "שאין", "לבו", "גס", "בה:"]) ∧
    (secondGet5074 false = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.LodgedTogetherAfterDivorce
