import VerifiedTalmud.Catalog
/-! 9b:6–7. Code 1 is the day he brings his offerings, 0 the day he shaves. Rabbi reads “he shall sanctify his head that day” as the day of the offerings. Rabbi Yose son of Rabbi Yehuda: from the day of his shaving. -/
namespace Talmud.CountingFromOfferingsOrShaving
open Catalog

def paragraph6 : List String := ["ומאי", "דרבי", "יוסי", "בר'", "יהודה", "דתניא", "(במדבר", "ו,", "יא)", "וקדש", "את", "ראשו", "ביום", "ההוא", "ביום", "הבאת", "קרבנותיו", "דברי", "רבי"]
def paragraph7 : List String := ["ר\"י", "בר'", "יהודה", "אומר", "ביום", "תגלחתו:"]

def words : List String := paragraph6 ++ paragraph7
abbrev countsFrom (p : Person) : Nat := if p = «rabi» then 1 else if p = «rabbi-yose-b-yehudah» then 0 else 2

def inPassage (p : Person) : Bool :=
  if p = «rabi» then decide ((words.drop 17).take 2 = ["דברי", "רבי"]) else
  if p = «rabbi-yose-b-yehudah» then decide ((words.drop 19).take 3 = ["ר\"י", "בר'", "יהודה"]) else
  false

theorem textualCase  :
    (inPassage «rabi» = true ∧
     inPassage «rabbi-yose-b-yehudah» = true ∧
     (words.drop 14).take 3 = ["ביום", "הבאת", "קרבנותיו"]) ∧
    (countsFrom «rabi» = 1) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabi» = true ∧
     inPassage «rabbi-yose-b-yehudah» = true ∧
     (words.drop 23).take 2 = ["ביום", "תגלחתו:"]) ∧
    (countsFrom «rabbi-yose-b-yehudah» = 0) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.CountingFromOfferingsOrShaving
