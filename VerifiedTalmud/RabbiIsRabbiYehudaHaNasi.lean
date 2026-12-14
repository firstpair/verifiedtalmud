import VerifiedTalmud.Catalog
/-! 63a:3–4. By Torah law she is betrothed; the Sages voided it because of enmity. The flags mark his view and the decree. “Rabbi” and Rabbi Yehuda HaNasi are one person, so adding him adds no name. -/
namespace Talmud.RabbiIsRabbiYehudaHaNasi
open Catalog

def paragraph3 : List String := ["רבי", "יהודה", "הנשיא", "אומר", "מקודשת", "ומה", "טעם", "אמרו", "אינה", "מקודשת", "משום", "איבה"]
def paragraph4 : List String := ["ונחשוב", "נמי", "רבי", "יהודה", "הנשיא", "היינו", "רבי", "היינו", "ר'", "יהודה", "הנשיא"]

def words : List String := paragraph3 ++ paragraph4
abbrev betrothalTakes (rabiView enmityDecree : Bool) : Bool := rabiView && !enmityDecree
abbrev counted : List String := ["Rabbi Meir", "Rabbi"]

def inPassage (p : Person) : Bool :=
  if p = «rabi» then decide ((words.drop 0).take 3 = ["רבי", "יהודה", "הנשיא"]) else
  false

theorem textualCase  :
    (inPassage «rabi» = true ∧
     (words.drop 5).take 7 = ["ומה", "טעם", "אמרו", "אינה", "מקודשת", "משום", "איבה"]) ∧
    (betrothalTakes true true = false ∧ betrothalTakes true false = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabi» = true ∧
     (words.drop 17).take 6 = ["היינו", "רבי", "היינו", "ר'", "יהודה", "הנשיא"]) ∧
    ((counted ++ ["Rabbi"]).eraseDups.length = 2) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.RabbiIsRabbiYehudaHaNasi
