import VerifiedTalmud.Catalog
/-! 62b:4. Track only the cited sufficient case involving absorbed impure liquid, shards in the airspace and heat causing eventual release. Compare expected release with a stricter observation requirement in a heated oven before visible emergence. -/
namespace Talmud.AbsorbedLiquidAndTheHeatedOven
open Catalog

def words : List String := ["תנן", "התם", "חרסין", "שנשתמש", "בהן", "זב", "שבלעו", "משקין", "ונפלו", "לאויר", "התנור", "והוסק", "התנור", "התנור", "טמא", "שסוף", "משקה", "לצאת"]

abbrev releaseCase (absorbed inside heated : Bool) := absorbed && inside && heated

theorem textualCase (a i : Bool) :
    ((words.drop 2).take 11 = ["חרסין", "שנשתמש", "בהן", "זב", "שבלעו", "משקין", "ונפלו", "לאויר", "התנור", "והוסק", "התנור"] ∧
     (words.drop 15).take 3 = ["שסוף", "משקה", "לצאת"]) ∧
    (releaseCase a i true = true ↔ a = true ∧ i = true) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases i <;> decide

theorem consequence  :
    ((words.drop 11).take 7 = ["והוסק", "התנור", "התנור", "טמא", "שסוף", "משקה", "לצאת"]) ∧
    (releaseCase true true true ≠ (releaseCase true true true && false)) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.AbsorbedLiquidAndTheHeatedOven
