import VerifiedTalmud.Catalog
/-! 37b:7–8. The flag says whether one follows the Rabbis. Not needed. -/
namespace Talmud.ProsbolDisputeOfTannaim
open Catalog

def paragraph7 : List String := ["תנן", "וכן", "בעל", "חוב", "שמוציא", "שטר", "חוב", "ואין", "עמו", "פרוסבול", "הרי", "אלו", "לא", "יפרעו"]
def paragraph8 : List String := ["תנאי", "היא", "דתניא", "המוציא", "שטר", "חוב", "צריך", "שיהא", "עמו", "פרוסבול", "וחכמים", "אומרים", "אינו", "צריך:"]

def words : List String := paragraph7 ++ paragraph8
abbrev needsProsbol3338 (rabbis : Bool) : Bool := !rabbis

theorem textualCase  :
    ((words.drop 1).take 13 = ["וכן", "בעל", "חוב", "שמוציא", "שטר", "חוב", "ואין", "עמו", "פרוסבול", "הרי", "אלו", "לא", "יפרעו"]) ∧
    (needsProsbol3338 false = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 24).take 4 = ["וחכמים", "אומרים", "אינו", "צריך:"]) ∧
    (needsProsbol3338 true = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ProsbolDisputeOfTannaim
