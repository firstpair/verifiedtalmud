import VerifiedTalmud.Catalog
/-! 87a:6. Assume the measure determines transfer as in this case. Its completion, independent of the direction of the price change, switches the exposure from seller to buyer. Distinguish breakage in the broker’s charge from direct sale. In the broker case the filling stage does not redirect that loss. -/
namespace Talmud.FullMeasureAndBrokenBarrel
open Catalog

def words : List String := ["מתני׳", "המוכר", "יין", "ושמן", "לחבירו", "והוקרו", "או", "שהוזלו", "אם", "עד", "שלא", "נתמלאת", "המדה", "למוכר", "משנתמלאת", "המדה", "ללוקח", "ואם", "היה", "סרסור", "ביניהן", "נשברה", "החבית", "נשברה", "לסרסור"]

inductive Party where
  | seller | buyer | intermediary
  deriving DecidableEq
def holder (full : Bool) := if full then Party.buyer else Party.seller
def loss (broker full : Bool) := if broker then Party.intermediary else holder full

theorem textualCase (full : Bool) :
    ((words.drop 5).take 3 = ["והוקרו", "או", "שהוזלו"] ∧
     (words.drop 9).take 8 = ["עד", "שלא", "נתמלאת", "המדה", "למוכר", "משנתמלאת", "המדה", "ללוקח"]) ∧
    ((holder full = .seller ↔ full = false) ∧ (holder full = .buyer ↔ full = true)) := by
  refine ⟨by decide, ?_⟩
  cases full <;> decide

theorem consequence (broker full : Bool) :
    ((words.drop 17).take 8 = ["ואם", "היה", "סרסור", "ביניהן", "נשברה", "החבית", "נשברה", "לסרסור"]) ∧
    (loss broker full = .intermediary ↔ broker = true) := by
  refine ⟨by decide, ?_⟩
  cases broker <;> cases full <;> decide

end Talmud.FullMeasureAndBrokenBarrel
