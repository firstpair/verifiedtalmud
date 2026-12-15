import VerifiedTalmud.Catalog
/-! 89a:7. The coordinates represent principal and supplement. Local writing practice makes no difference to collection of principal on this document alone. The marriage contract supplies the supplement alone under the division attributed to Rav. -/
namespace Talmud.RavsDivisionOfCollection
open Catalog

def words : List String := ["ואף", "רב", "הדר", "ביה", "דאמר", "רב", "בין", "במקום", "שכותבין", "בין", "במקום", "שאין", "כותבין", "גט", "גובה", "עיקר", "כתובה", "גובה", "תוספת", "וכל", "הרוצה", "להשיב", "יבא", "וישיב"]

abbrev collect (_writes get contract : Bool) := (get,contract)

def inPassage (p : Person) : Bool :=
  if p = «rav» then decide ((words.drop 4).take 2 = ["דאמר", "רב"]) else
  false

theorem textualCase (w : Bool) :
    (inPassage «rav» = true ∧
     (words.drop 6).take 7 = ["בין", "במקום", "שכותבין", "בין", "במקום", "שאין", "כותבין"] ∧
     (words.drop 13).take 3 = ["גט", "גובה", "עיקר"]) ∧
    (collect w true false = (true,false)) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

theorem consequence (w : Bool) :
    (inPassage «rav» = true ∧
     (words.drop 16).take 3 = ["כתובה", "גובה", "תוספת"]) ∧
    (collect w false true = (false,true) ∧ collect w false true ≠ collect w true false) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

end Talmud.RavsDivisionOfCollection
