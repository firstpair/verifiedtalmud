import VerifiedTalmud.Catalog
/-! 110a:12. A true first flag marks two cups and a false one four. The second flag marks deliberate drinking. The model merges killing and injuring into one flag of exposure. The text distinguishes their severity. -/
namespace Talmud.DemonPairsRule
open Catalog

def words : List String := ["אמר", "רב", "פפא", "אמר", "לי", "יוסף", "שידא", "בתרי", "קטלינן", "בארבעה", "לא", "קטלינן", "בארבעה", "מזקינן", "בתרי", "בין", "בשוגג", "בין", "במזיד", "בארבעה", "במזיד", "אין", "בשוגג", "לא"]

abbrev exposed (two deliberate : Bool) := two || deliberate

def inPassage (p : Person) : Bool :=
  if p = «rav-pappa» then decide ((words.drop 2).take 1 = ["פפא"]) else
  false

theorem textualCase (d : Bool) :
    (inPassage «rav-pappa» = true ∧
     (words.drop 14).take 5 = ["בתרי", "בין", "בשוגג", "בין", "במזיד"]) ∧
    (exposed true d = true) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

theorem consequence (t d : Bool) :
    (inPassage «rav-pappa» = true ∧
     (words.drop 19).take 5 = ["בארבעה", "במזיד", "אין", "בשוגג", "לא"]) ∧
    (exposed t d = false ↔ t = false ∧ d = false) := by
  refine ⟨by decide, ?_⟩
  cases t <;> cases d <;> decide

end Talmud.DemonPairsRule
