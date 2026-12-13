import VerifiedTalmud.Catalog
/-! 21b:16. Rav Yehuda reports Shmuel’s account of Solomon’s enactments. Of the two quotations from Proverbs, the exact common word forms in the order of the first are “my son,” “wise” and “my heart.” Filtering the second passage by the first reverses the two opening shared terms while preserving the final shared term. The verbs for rejoicing are not identical word forms. -/
namespace Talmud.SolomonAndTheTwoResponsesFromProverbs
open Catalog

def words : List String := ["אמר", "רב", "יהודה", "אמר", "שמואל", "בשעה", "שתיקן", "שלמה", "עירובין", "ונטילת", "ידים", "יצתה", "בת", "קול", "ואמרה", "(משלי", "כג,", "טו)", "בני", "אם", "חכם", "לבך", "ישמח", "לבי", "גם", "אני", "ואומר", "(משלי", "כז,", "יא)", "חכם", "בני", "ושמח", "לבי", "ואשיבה", "חרפי", "דבר"]

def first := (words.drop 18).take 8
def second := words.drop 30
def shared := first.filter (fun w => second.contains w)

def inPassage (p : Person) : Bool :=
  if p = «rav-yehudah-b-yechezkel» then decide ((words.drop 1).take 2 = ["רב", "יהודה"]) else
  if p = «shmuel-(amora)» then decide ((words.drop 4).take 1 = ["שמואל"]) else
  if p = «king-solomon» then decide ((words.drop 7).take 1 = ["שלמה"]) else
  false

theorem textualCase  :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     inPassage «king-solomon» = true ∧
     (words.drop 5).take 6 = ["בשעה", "שתיקן", "שלמה", "עירובין", "ונטילת", "ידים"] ∧
     (words.drop 18).take 8 = ["בני", "אם", "חכם", "לבך", "ישמח", "לבי", "גם", "אני"] ∧
     (words.drop 30).take 7 = ["חכם", "בני", "ושמח", "לבי", "ואשיבה", "חרפי", "דבר"]) ∧
    (shared = ["בני","חכם","לבי"]) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     inPassage «king-solomon» = true ∧
     (words.drop 11).take 4 = ["יצתה", "בת", "קול", "ואמרה"] ∧
     (words.drop 18).take 3 = ["בני", "אם", "חכם"] ∧
     (words.drop 30).take 4 = ["חכם", "בני", "ושמח", "לבי"]) ∧
    (second.filter (fun w => first.contains w) = ["חכם","בני","לבי"] ∧ first.length = 8 ∧ second.length = 7) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.SolomonAndTheTwoResponsesFromProverbs
