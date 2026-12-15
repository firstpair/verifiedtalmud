import VerifiedTalmud.Catalog
/-! 44b:4. Model the urgent need as overriding embarrassment. The warning moves the observer from distant to approaching. Read the retort as emphasizing proximity. This models his response alone. -/
namespace Talmud.UrgencyOnTheBridge
open Catalog

def words : List String := ["מר", "בר", "רב", "אשי", "איצטריך", "אגודא", "גמלא", "אשתין", "אמרו", "ליה", "חמתך", "קאתיא", "אמר", "להו", "באודנה"]

inductive Proximity where | distant | approaching | beside deriving DecidableEq
abbrev delay (urgent : Bool) (p : Proximity) := urgent = false ∧ p ≠ .distant

def inPassage (p : Person) : Bool :=
  if p = «mar-b-rav-ashi» then decide ((words.drop 0).take 4 = ["מר", "בר", "רב", "אשי"]) else
  false

theorem textualCase  :
    (inPassage «mar-b-rav-ashi» = true ∧
     (words.drop 4).take 4 = ["איצטריך", "אגודא", "גמלא", "אשתין"] ∧
     (words.drop 10).take 2 = ["חמתך", "קאתיא"]) ∧
    (delay true .distant ↔ delay true .approaching) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (p : Proximity) :
    (inPassage «mar-b-rav-ashi» = true ∧
     (words.drop 12).take 3 = ["אמר", "להו", "באודנה"]) ∧
    (¬ delay true p) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

end Talmud.UrgencyOnTheBridge
