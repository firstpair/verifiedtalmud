import VerifiedTalmud.Catalog
/-! 50b:1. Produce. Bring too. -/
namespace Talmud.SeventhYearProduceMoved
open Catalog

def words : List String := ["ואל", "ישנה", "אדם", "מפני", "המחלוקת", "כיוצא", "בו", "המוליך", "פירות", "שביעית", "ממקום", "שכלו", "למקום", "שלא", "כלו", "או", "ממקום", "שלא", "כלו", "למקום", "שכלו", "חייב", "לבער", "ר'", "יהודה", "אומר", "צא", "והבא", "לך", "אף", "אתה:"]

abbrev remove5431 : Bool := true

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 23).take 2 = ["ר'", "יהודה"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 7).take 8 = ["המוליך", "פירות", "שביעית", "ממקום", "שכלו", "למקום", "שלא", "כלו"]) ∧
    (remove5431 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 26).take 5 = ["צא", "והבא", "לך", "אף", "אתה:"]) ∧
    (remove5431 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.SeventhYearProduceMoved
