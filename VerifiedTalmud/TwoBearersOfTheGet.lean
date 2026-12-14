import VerifiedTalmud.Catalog
/-! 16b:14. The Mishnah’s dispute concerns two who attest the writing and one who attests the signing; Rabbi Yehuda validates and the Rabbis do not. The amora Rav Yehuda speaks; the tanna Rabbi Yehuda disputes with the Rabbis. -/
namespace Talmud.TwoBearersOfTheGet
open Catalog

def words : List String := ["אתמר", "נמי", "אמר", "רב", "יהודה", "שנים", "שהביאו", "גט", "ממדינת", "הים", "באנו", "למחלוקת", "רבי", "יהודה", "ורבנן"]

abbrev valid (bothAttestSigning followsRabbiYehuda : Bool) := bothAttestSigning || followsRabbiYehuda
def named (tanna : Bool) : Person := if tanna then «rabbi-yehudah-b-ilai» else «rav-yehudah-b-yechezkel»

def inPassage (p : Person) : Bool :=
  if p = «rav-yehudah-b-yechezkel» then decide ((words.drop 3).take 2 = ["רב", "יהודה"]) else
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 12).take 3 = ["רבי", "יהודה", "ורבנן"]) else
  false

theorem textualCase (y : Bool) :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 5).take 5 = ["שנים", "שהביאו", "גט", "ממדינת", "הים"]) ∧
    (valid false y = true ↔ y = true) := by
  refine ⟨by decide, ?_⟩
  cases y <;> decide

theorem consequence  :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 10).take 5 = ["באנו", "למחלוקת", "רבי", "יהודה", "ורבנן"]) ∧
    (named true = «rabbi-yehudah-b-ilai» ∧ named false = «rav-yehudah-b-yechezkel») := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TwoBearersOfTheGet
