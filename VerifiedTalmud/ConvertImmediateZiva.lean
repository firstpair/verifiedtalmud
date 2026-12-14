import VerifiedTalmud.Catalog
/-! 66a:4–5. A true flag marks an external cause to which the discharge may be attributed. Rava cites the convert’s immediate impurity. The reply counts conversion itself as the illness, so the model marks it as illness. -/
namespace Talmud.ConvertImmediateZiva
open Catalog

def paragraph4 : List String := ["אלא", "אמר", "רב", "אדא", "בר", "אהבה", "לומר", "שאין", "תולין", "בה"]
def paragraph5 : List String := ["סבר", "רב", "פפא", "קמיה", "דרבא", "למימר", "איידי", "חולשא", "הוא", "דחזי", "א\"ל", "רבא", "והתנן", "גר", "שנתגייר", "מטמא", "מיד", "בזיבה", "א\"ל", "אין", "לך", "חולי", "גדול", "מזה"]

def words : List String := paragraph4 ++ paragraph5
abbrev excused (illness : Bool) := illness

def inPassage (p : Person) : Bool :=
  if p = «rav-pappa» then decide ((words.drop 12).take 1 = ["פפא"]) else
  if p = «rava» then decide ((words.drop 21).take 1 = ["רבא"]) else
  false

theorem textualCase (i : Bool) :
    (inPassage «rav-pappa» = true ∧
     inPassage «rava» = true ∧
     (words.drop 7).take 3 = ["שאין", "תולין", "בה"]) ∧
    ((!excused i) = true ↔ i = false) := by
  refine ⟨by decide, ?_⟩
  cases i <;> decide

theorem consequence (i : Bool) :
    (inPassage «rav-pappa» = true ∧
     inPassage «rava» = true ∧
     (words.drop 23).take 5 = ["גר", "שנתגייר", "מטמא", "מיד", "בזיבה"] ∧
     (words.drop 29).take 5 = ["אין", "לך", "חולי", "גדול", "מזה"]) ∧
    (excused (i || true) = true) := by
  refine ⟨by decide, ?_⟩
  cases i <;> decide

end Talmud.ConvertImmediateZiva
