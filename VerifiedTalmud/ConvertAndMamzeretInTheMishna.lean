import VerifiedTalmud.Catalog
/-! 74a:14–15. The first flag marks wording about a convert, the second wording about all who may not enter the congregation. The mishna speaks generally, not of a convert. Rav Yehuda states the explanation, which the next paragraph gives; a wording specific to a convert is not what the mishna has. Rav Yehuda is Rav Yehuda bar Yeḥezkel. -/
namespace Talmud.ConvertAndMamzeretInTheMishna
open Catalog

def paragraph14 : List String := ["וכי", "תימא", "ר\"י", "אוסר", "אגר", "בממזרת", "מידי", "גר", "בממזרת", "קתני", "כל", "האסורין", "לבא", "בקהל", "קתני"]
def paragraph15 : List String := ["אמר", "רב", "יהודה"]

def words : List String := paragraph14 ++ paragraph15
abbrev mishnaTeaches (convertCase generalCase : Bool) : Bool := generalCase && !convertCase

def inPassage (p : Person) : Bool :=
  if p = «rav-yehudah-b-yechezkel» then decide ((words.drop 17).take 1 = ["יהודה"]) else
  false

theorem textualCase  :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     (words.drop 6).take 4 = ["מידי", "גר", "בממזרת", "קתני"]) ∧
    (mishnaTeaches false true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     (words.drop 15).take 3 = ["אמר", "רב", "יהודה"]) ∧
    (mishnaTeaches true true = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ConvertAndMamzeretInTheMishna
