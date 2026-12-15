import VerifiedTalmud.Catalog
/-! 18a:8. Assume the other conditions for the court’s action. Distinguish the principal theft liability from the additional payment and liability for false testimony. Apply the baraita within the theft under discussion. Leave the treatment of distinct thefts to the subsequent resolution. -/
namespace Talmud.TheTheftAndTheSecondSaleObjection
open Catalog

def words : List String := ["ואינה", "נמכרת", "ונשנית:", "מכלל", "דעבד", "עברי", "נמכר", "ונשנה", "והתניא", "(שמות", "כב,", "ב)", "בגניבתו", "ולא", "בכפילו", "בגניבתו", "ולא", "בזממו", "בגניבתו", "כיון", "שנמכר", "פעם", "אחת", "שוב", "אי", "אתה", "רשאי", "למוכרו"]

inductive Ground where | theft | doublePayment | falseTestimony deriving DecidableEq
open Ground
abbrev available (g : Ground) (alreadySold : Bool) := g = theft ∧ alreadySold = false

theorem textualCase (g : Ground) :
    ((words.drop 12).take 6 = ["בגניבתו", "ולא", "בכפילו", "בגניבתו", "ולא", "בזממו"]) ∧
    (available g false ↔ g = theft) := by
  refine ⟨by decide, ?_⟩
  cases g <;> decide

theorem consequence  :
    ((words.drop 18).take 10 = ["בגניבתו", "כיון", "שנמכר", "פעם", "אחת", "שוב", "אי", "אתה", "רשאי", "למוכרו"]) ∧
    (available theft false ∧ ∀ g, ¬ available g true) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩; intro g; cases g <;> decide

end Talmud.TheTheftAndTheSecondSaleObjection
