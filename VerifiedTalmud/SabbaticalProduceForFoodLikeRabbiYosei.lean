import VerifiedTalmud.Catalog
/-! 102a:7–8. It is Rabbi Yosei’s, since for the Rabbis soaking and laundering would also be excluded. The first flag is use for food; the second that soaking is allowed. If the improvement exceeds the expense, the owner pays the expense; Rabbi Yehuda takes the improvement into account. The first flag is that the wool was improved; the second that Rabbi Yehuda’s view is followed. -/
namespace Talmud.SabbaticalProduceForFoodLikeRabbiYosei
open Catalog

def paragraph7 : List String := ["כמאן", "אזלא", "הא", "דתניא", "לאכלה", "ולא", "למלוגמא", "לאכלה", "ולא", "לזילוף", "לאכלה", "ולא", "לעשות", "ממנה", "אפיקטויזין", "כמאן", "כר'", "יוסי", "דאי", "כרבנן", "איכא", "נמי", "משרה", "וכבוסה:"]
def paragraph8 : List String := ["רבי", "יהודה", "אומר", "אם", "השבח", "כו':", "(סימן", "סבן)"]

def words : List String := paragraph7 ++ paragraph8
abbrev permittedUse (forFood : Bool) (soakingAllowed : Bool) : Bool := forFood || soakingAllowed
abbrev yehudaPays (improved : Bool) (yehuda : Bool) : Bool := improved && yehuda

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yose-b-chalafta» then decide ((words.drop 16).take 2 = ["כר'", "יוסי"]) else
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 24).take 2 = ["רבי", "יהודה"]) else
  false

theorem textualCase (s : Bool) :
    (inPassage «rabbi-yose-b-chalafta» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 4).take 3 = ["לאכלה", "ולא", "למלוגמא"]) ∧
    (permittedUse true s = true ∧ permittedUse false false = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (i : Bool) :
    (inPassage «rabbi-yose-b-chalafta» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 24).take 5 = ["רבי", "יהודה", "אומר", "אם", "השבח"]) ∧
    (yehudaPays true true = true ∧ yehudaPays i false = false) := by
  refine ⟨by decide, ?_⟩
  cases i <;> decide

end Talmud.SabbaticalProduceForFoodLikeRabbiYosei
