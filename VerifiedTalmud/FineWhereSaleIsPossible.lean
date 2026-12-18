import VerifiedTalmud.Catalog
/-! 29b:1. Rabbi Meir’s principle at 29a:5 makes sale and fine exclusive. The emended view of the Rabbis at 29a:6–29b:1 grants the fine from three years and one day. Only these two conditions vary. Compare a young woman past the age of sale with a girl under three. Both views give the fine in the first case and deny it in the second. The model assumes that the two conditions are never both false. -/
namespace Talmud.FineWhereSaleIsPossible
open Catalog

def words : List String := ["אף", "קנס", "במקום", "מכר"]

def context29ap5 : List String := ["אמר", "רב", "יהודה", "אמר", "רב", "רבי", "מאיר", "היא", "דתניא", "קטנה", "מבת", "יום", "אחד", "ועד", "שתביא", "שתי", "שערות", "יש", "לה", "מכר", "ואין", "לה", "קנס", "ומשתביא", "שתי", "שערות", "ועד", "שתיבגר", "יש", "לה", "קנס", "ואין", "לה", "מכר", "דברי", "רבי", "מאיר", "שהיה", "רבי", "מאיר", "אומר", "כל", "מקום", "שיש", "מכר", "אין", "קנס", "וכל", "מקום", "שיש", "קנס", "אין", "מכר"]
abbrev meir2143 (sale : Bool) := !sale
abbrev rabbis2143 (threeYears : Bool) := threeYears
def inPassage (p : Person) : Bool :=
  if p = «rabbi-meir» then decide ((context29ap5.drop 5).take 2 = ["רבי", "מאיר"]) else
  false

theorem textualCase (t : Bool) :
    (inPassage «rabbi-meir» = true ∧
     (words.drop 0).take 4 = ["אף", "קנס", "במקום", "מכר"]) ∧
    (rabbis2143 t ≠ meir2143 true ↔ t = true) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

theorem consequence (s t : Bool) :
    (inPassage «rabbi-meir» = true ∧
     (words.drop 0).take 4 = ["אף", "קנס", "במקום", "מכר"]) ∧
    (meir2143 s = rabbis2143 t ↔ s ≠ t) := by
  refine ⟨by decide, ?_⟩
  cases s <;> cases t <;> decide

end Talmud.FineWhereSaleIsPossible
