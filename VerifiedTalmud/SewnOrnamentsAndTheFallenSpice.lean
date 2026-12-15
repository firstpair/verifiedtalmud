import VerifiedTalmud.Catalog
/-! 64b:4–7. For the named ornaments require sewing. For the spice require prior placement and exclude replacement after it falls. The separate courtyard cases are outside these tests. Use one category for the dental examples in the aligned mishna. Hold the other conditions favorable. -/
namespace Talmud.SewnOrnamentsAndTheFallenSpice
open Catalog

def paragraph4 : List String := ["ובטוטפת", "ובסרביטין", "בזמן", "שהן", "תפורין"]
def paragraph5 : List String := ["בכבול", "ובפאה", "נכרית", "לחצר", "במוך", "שבאזנה", "ובמוך", "שבסנדלה", "ובמוך", "שהתקינה", "לנדתה"]
def paragraph6 : List String := ["בפילפל", "ובגלגל", "מלח", "וכל", "דבר", "שניתן", "לתוך", "פיה", "ובלבד", "שלא", "תתן", "לכתחלה", "בשבת", "ואם", "נפל", "לא", "תחזיר"]
def paragraph7 : List String := ["שן", "תותבת", "שן", "של", "זהב", "רבי", "מתיר", "וחכמים", "אוסרים:"]

def words : List String := paragraph4 ++ paragraph5 ++ paragraph6 ++ paragraph7
inductive Item where | ornament | spice | tooth deriving DecidableEq
abbrev allowed (rabbi sewn presentBefore fell : Bool) : Item → Bool
  | .ornament => sewn
  | .spice => presentBefore && !fell
  | .tooth => rabbi

def inPassage (p : Person) : Bool :=
  if p = «rabi» then decide ((words.drop 38).take 2 = ["רבי", "מתיר"]) else
  false

theorem textualCase (r s p f : Bool) :
    (inPassage «rabi» = true ∧
     (words.drop 0).take 5 = ["ובטוטפת", "ובסרביטין", "בזמן", "שהן", "תפורין"] ∧
     (words.drop 24).take 9 = ["ובלבד", "שלא", "תתן", "לכתחלה", "בשבת", "ואם", "נפל", "לא", "תחזיר"]) ∧
    (allowed r s p f .ornament = true ∧ allowed r s p f .spice = true ↔ s = true ∧ p = true ∧ f = false) := by
  refine ⟨by decide, ?_⟩
  cases r <;> cases s <;> cases p <;> cases f <;> decide

theorem consequence (i : Item) :
    (inPassage «rabi» = true ∧
     (words.drop 33).take 9 = ["שן", "תותבת", "שן", "של", "זהב", "רבי", "מתיר", "וחכמים", "אוסרים:"]) ∧
    (allowed true true true false i ≠ allowed false true true false i ↔ i = .tooth) := by
  refine ⟨by decide, ?_⟩
  cases i <;> decide

end Talmud.SewnOrnamentsAndTheFallenSpice
