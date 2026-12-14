import VerifiedTalmud.Catalog
/-! 21b:7–8. The first flag marks the gentile as recipient and the second a sale; the first view is attributed to Rabbi Meir in the next paragraph. On his view the words are read as written: a gift to the resident alien and a sale to the gentile. -/
namespace Talmud.GivingAndSellingCarcass
open Catalog

def paragraph7 : List String := ["דתניא", "(דברים", "יד,", "כא)", "לא", "תאכלו", "כל", "נבלה", "לגר", "אשר", "בשעריך", "תתננה", "ואכלה", "או", "מכור", "לנכרי", "וגו'", "אין", "לי", "אלא", "לגר", "בנתינה", "ולנכרי", "במכירה", "לגר", "במכירה", "מנין", "ת\"ל", "לגר", "אשר", "בשעריך", "תתננה", "או", "מכור", "לנכרי", "בנתינה", "מנין", "תלמוד", "לומר", "תתננה", "ואכלה", "או", "מכור", "לנכרי", "נמצאת", "אומר", "אחד", "גר", "ואחד", "נכרי", "בין", "במכירה", "בין", "בנתינה", "דברי", "ר'", "מאיר"]
def paragraph8 : List String := ["ר'", "יהודה", "אומר", "דברים", "ככתבן", "לגר", "בנתינה", "ולנכרי", "במכירה", "מאי", "טעמא", "דרבי", "יהודה", "אי", "סלקא", "דעתך", "כדאמר", "ר'", "מאיר", "ליכתוב", "רחמנא", "לגר", "אשר", "בשעריך", "תתננה", "ואכלה", "ומכור", "או", "למה", "לי", "שמע", "מינה", "לדברים", "ככתבן"]

def words : List String := paragraph7 ++ paragraph8
abbrev allowed (toGentile bySale yehudaView : Bool) := !yehudaView || (toGentile == bySale)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 58).take 2 = ["יהודה", "אומר"]) else
  if p = «rabbi-meir» then decide ((words.drop 56).take 1 = ["מאיר"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «rabbi-meir» = true ∧
     (words.drop 24).take 3 = ["לגר", "במכירה", "מנין"]) ∧
    (allowed false true false = true ∧ allowed true false false = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (g s : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «rabbi-meir» = true ∧
     (words.drop 60).take 6 = ["דברים", "ככתבן", "לגר", "בנתינה", "ולנכרי", "במכירה"]) ∧
    (allowed g s true = true ↔ g = s) := by
  refine ⟨by decide, ?_⟩
  cases g <;> cases s <;> decide

end Talmud.GivingAndSellingCarcass
