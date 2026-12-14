import VerifiedTalmud.Catalog
/-! 37a:2. He sets aside Ayo’s report and keeps the mishna, where Rabbi Yehuda allows the conditional eruv. The first flag says Rabbi Yehuda permits in the eruv mishna, the second that he prohibits in the case of the coins. A mishna teaches that Rabbi Yehuda, Rabbi Yosei and Rabbi Shimon prohibit in a case that turns on retroactive clarification, so the contradiction returns. Rabbi Shimon, listed with the Tannaim of the mishna, is taken to be Rabbi Shimon bar Yoḥai. -/
namespace Talmud.UllaAyoBereiraContradiction
open Catalog

def words : List String := ["עולא", "אמר", "ליתא", "לאיו", "ממתני'", "ואלא", "הא", "דקתני", "ר'", "יהודה", "ורבי", "יוסי", "ורבי", "שמעון", "אוסרין"]

abbrev consistentYehuda (permitsInEruv prohibitsInCoins : Bool) : Bool := !(permitsInEruv && prohibitsInCoins)

def inPassage (p : Person) : Bool :=
  if p = «ulla» then decide ((words.drop 0).take 3 = ["עולא", "אמר", "ליתא"]) else
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 8).take 3 = ["ר'", "יהודה", "ורבי"]) else
  if p = «rabbi-yose-b-chalafta» then decide ((words.drop 10).take 3 = ["ורבי", "יוסי", "ורבי"]) else
  if p = «shimon-bar-yochai» then decide ((words.drop 12).take 3 = ["ורבי", "שמעון", "אוסרין"]) else
  false

theorem textualCase  :
    (inPassage «ulla» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «rabbi-yose-b-chalafta» = true ∧
     inPassage «shimon-bar-yochai» = true ∧
     (words.drop 0).take 5 = ["עולא", "אמר", "ליתא", "לאיו", "ממתני'"]) ∧
    (consistentYehuda true false = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (p : Bool) :
    (inPassage «ulla» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «rabbi-yose-b-chalafta» = true ∧
     inPassage «shimon-bar-yochai» = true ∧
     (words.drop 8).take 7 = ["ר'", "יהודה", "ורבי", "יוסי", "ורבי", "שמעון", "אוסרין"]) ∧
    (consistentYehuda true true = false ∧ consistentYehuda false p = true) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

end Talmud.UllaAyoBereiraContradiction
