import VerifiedTalmud.Catalog
/-! 68a:15. That they teach in his name that the halakha follows Rabbi Yehuda; the flags mark a proper teaching and its attribution. May you teach in my name all such fine statements: only proper teachings are welcome in his name. Rabbi Yehuda is the Tanna ben Ilai. -/
namespace Talmud.TeachEveryGoodWordInMyName
open Catalog

def words : List String := ["א\"ל", "רבא", "לרב", "חסדא", "דרשינן", "משמך", "הלכה", "כר'", "יהודה", "א\"ל", "יהא", "רעוא", "כל", "כי", "הני", "מילי", "מעלייתא", "תדרשו", "משמאי"]

abbrev welcome (proper inMyName : Bool) : Bool := proper && inMyName

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 0).take 2 = ["א\"ל", "רבא"]) else
  if p = «rav-chisda» then decide ((words.drop 2).take 2 = ["לרב", "חסדא"]) else
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 7).take 2 = ["כר'", "יהודה"]) else
  false

theorem textualCase (b : Bool) :
    (inPassage «rava» = true ∧
     inPassage «rav-chisda» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 4).take 3 = ["דרשינן", "משמך", "הלכה"]) ∧
    (welcome true true = true) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

theorem consequence (n p : Bool) :
    (inPassage «rava» = true ∧
     inPassage «rav-chisda» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 12).take 7 = ["כל", "כי", "הני", "מילי", "מעלייתא", "תדרשו", "משמאי"]) ∧
    (welcome false n = false ∧ welcome p true = p) := by
  refine ⟨by decide, ?_⟩
  cases n <;> cases p <;> decide

end Talmud.TeachEveryGoodWordInMyName
