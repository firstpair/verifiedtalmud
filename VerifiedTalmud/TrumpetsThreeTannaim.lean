import VerifiedTalmud.Catalog
/-! 36a:1. Moved. Three tannaim. -/
namespace Talmud.TrumpetsThreeTannaim
open Catalog

def words : List String := ["לתינוק", "בציבור", "נמי", "חזי", "לגמע", "לתינוק", "עני", "ותו", "הא", "דתניא", "כשם", "שמטלטלין", "את", "השופר", "כך", "מטלטלין", "את", "חצוצרות", "מני", "אלא", "לא", "קשיא", "הא", "ר'", "יהודה", "הא", "ר'", "שמעון", "הא", "ר'", "נחמיה"]

abbrev views5695 : Nat := 3

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 23).take 2 = ["ר'", "יהודה"]) else
  if p = «shimon-bar-yochai» then decide ((words.drop 26).take 2 = ["ר'", "שמעון"]) else
  if p = «rabbi-nehemiyah» then decide ((words.drop 29).take 2 = ["ר'", "נחמיה"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «shimon-bar-yochai» = true ∧
     inPassage «rabbi-nehemiyah» = true ∧
     (words.drop 10).take 8 = ["כשם", "שמטלטלין", "את", "השופר", "כך", "מטלטלין", "את", "חצוצרות"]) ∧
    (views5695 = 3) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «shimon-bar-yochai» = true ∧
     inPassage «rabbi-nehemiyah» = true ∧
     (words.drop 20).take 2 = ["לא", "קשיא"]) ∧
    (views5695 = 3) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TrumpetsThreeTannaim
