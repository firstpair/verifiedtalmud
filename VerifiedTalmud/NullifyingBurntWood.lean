import VerifiedTalmud.Catalog
/-! 4b:4–5. The first flag says the prohibition is only rabbinic, the second that it will become permitted later, the third that the prohibited item remains intact. The rule against nullifying ab initio applies to Torah prohibitions; a rabbinic prohibition without a later permission may be nullified. Rav Ashi’s rule applies only while the prohibited item exists intact; here the prohibited wood is being burnt away, so it no longer blocks nullification. The flags are as in the first theorem. -/
namespace Talmud.NullifyingBurntWood
open Catalog

def paragraph4 : List String := ["והא", "קא", "מבטל", "איסורא", "לכתחלה", "ותנן", "אין", "מבטלין", "איסור", "לכתחלה", "הני", "מילי", "בדאורייתא", "אבל", "בדרבנן", "מבטלין"]
def paragraph5 : List String := ["ולרב", "אשי", "דאמר", "כל", "דבר", "שיש", "לו", "מתירין", "אפילו", "בדרבנן", "לא", "בטיל", "מאי", "איכא", "למימר", "הני", "מילי", "היכא", "דאיתיה", "לאיסורא", "בעיניה", "הכא", "מקלא", "קלי", "איסורא"]

def words : List String := paragraph4 ++ paragraph5
abbrev nullifiable (rabbinicOnly hasPermit intactPresent : Bool) : Bool := rabbinicOnly && (!hasPermit || !intactPresent)

def inPassage (p : Person) : Bool :=
  if p = «rav-ashi» then decide ((words.drop 16).take 3 = ["ולרב", "אשי", "דאמר"]) else
  false

theorem textualCase (h i : Bool) :
    (inPassage «rav-ashi» = true ∧
     (words.drop 10).take 6 = ["הני", "מילי", "בדאורייתא", "אבל", "בדרבנן", "מבטלין"]) ∧
    (nullifiable false h i = false ∧ nullifiable true false i = true) := by
  refine ⟨by decide, ?_⟩
  cases h <;> cases i <;> decide

theorem consequence (i : Bool) :
    (inPassage «rav-ashi» = true ∧
     (words.drop 31).take 10 = ["הני", "מילי", "היכא", "דאיתיה", "לאיסורא", "בעיניה", "הכא", "מקלא", "קלי", "איסורא"]) ∧
    (nullifiable true true true = false ∧ nullifiable true true false = true) := by
  refine ⟨by decide, ?_⟩
  cases i <;> decide

end Talmud.NullifyingBurntWood
