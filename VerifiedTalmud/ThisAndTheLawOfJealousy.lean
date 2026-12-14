import VerifiedTalmud.Catalog
/-! 19a:3–5. “The law” includes all cases and “this” excludes only one husband with one paramour. The first flag is two husbands; the second two paramours. “This” excludes the two cases with one husband, and “the law” includes the two with two husbands; the number of paramours does not matter. -/
namespace Talmud.ThisAndTheLawOfJealousy
open Catalog

def paragraph3 : List String := ["ת\"ק", "סבר", "תורת", "לרבויי", "כולהי", "זאת", "למעוטי", "איש", "אחד", "ובועל", "אחד"]
def paragraph4 : List String := ["ורבנן", "בתראי", "סברי", "זאת", "למעוטי", "כולהי", "תורת", "לרבויי", "שני", "אנשים", "ושני", "בועלין"]
def paragraph5 : List String := ["ור'", "יהודה", "זאת", "למעוטי", "תרתי", "תורת", "לרבות", "תרתי", "זאת", "למעוטי", "תרתי", "איש", "אחד", "ובועל", "אחד", "איש", "אחד", "ושני", "בועלין", "תורת", "לרבויי", "תרתי", "שני", "אנשים", "ובועל", "אחד", "שני", "אנשים", "ושני", "בועלין"]

def words : List String := paragraph3 ++ paragraph4 ++ paragraph5
abbrev tannaKamma (twoHusbands twoParamours : Bool) := twoHusbands || twoParamours
abbrev yehudaRule (twoHusbands twoParamours : Bool) := twoHusbands

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 23).take 2 = ["ור'", "יהודה"]) else
  false

theorem textualCase (h p : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 0).take 11 = ["ת\"ק", "סבר", "תורת", "לרבויי", "כולהי", "זאת", "למעוטי", "איש", "אחד", "ובועל", "אחד"]) ∧
    (tannaKamma h p = (h || p) ∧ tannaKamma false false = false) := by
  refine ⟨by decide, ?_⟩
  cases h <;> cases p <;> decide

theorem consequence (h p : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 23).take 8 = ["ור'", "יהודה", "זאת", "למעוטי", "תרתי", "תורת", "לרבות", "תרתי"]) ∧
    (yehudaRule h p = h) := by
  refine ⟨by decide, ?_⟩
  cases h <;> cases p <;> decide

end Talmud.ThisAndTheLawOfJealousy
