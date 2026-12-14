import VerifiedTalmud.Catalog
/-! 46b:8–9. The flags select Rabbi Yehuda’s view and say whether the man was circumcised and whether he immersed. Rabbi Yehuda accepts either act; Rabbi Yosei requires both. Both are the Tannaim Rabbi Yehuda bar Ilai and Rabbi Yosei ben Ḥalafta. The flag selects Rabbi Yehuda’s view. For him the circumcised man is already a convert, so immersion does not change his status and is permitted on Shabbat; for Rabbi Yosei it would. -/
namespace Talmud.ImmersingACircumcisedConvertOnShabbat
open Catalog

def paragraph8 : List String := ["דתניא", "הרי", "שבא", "ואמר", "מלתי", "ולא", "טבלתי", "מטבילין", "אותו", "ומה", "בכך", "דברי", "ר'", "יהודה", "רבי", "יוסי", "אומר", "אין", "מטבילין"]
def paragraph9 : List String := ["לפיכך", "מטבילין", "גר", "בשבת", "דברי", "ר'", "יהודה", "ור'", "יוסי", "אומר", "אין", "מטבילין"]

def words : List String := paragraph8 ++ paragraph9
abbrev convert (yehudaView circumcised immersed : Bool) := if yehudaView then circumcised || immersed else circumcised && immersed
abbrev immerseOnShabbat (yehudaView circumcised : Bool) := convert yehudaView circumcised false

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 9).take 5 = ["ומה", "בכך", "דברי", "ר'", "יהודה"]) else
  if p = «rabbi-yose-b-chalafta» then decide ((words.drop 14).take 4 = ["רבי", "יוסי", "אומר", "אין"]) else
  false

theorem textualCase (c i : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «rabbi-yose-b-chalafta» = true ∧
     (words.drop 7).take 4 = ["מטבילין", "אותו", "ומה", "בכך"]) ∧
    (convert true c i = (c || i) ∧ convert false c i = (c && i)) := by
  refine ⟨by decide, ?_⟩
  cases c <;> cases i <;> decide

theorem consequence (y : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «rabbi-yose-b-chalafta» = true ∧
     (words.drop 19).take 4 = ["לפיכך", "מטבילין", "גר", "בשבת"]) ∧
    (immerseOnShabbat y true = y) := by
  refine ⟨by decide, ?_⟩
  cases y <;> decide

end Talmud.ImmersingACircumcisedConvertOnShabbat
