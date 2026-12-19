import VerifiedTalmud.Catalog
/-! 96a:3. Once. By implication. -/
namespace Talmud.DisputedOnceByImplication
open Catalog

def words : List String := ["והא", "אפליגו", "בה", "חדא", "זימנא", "חדא", "מכלל", "דחברתה", "איתמר:"]

abbrev implied4705 : Bool := true

theorem textualCase  :
    ((words.drop 0).take 5 = ["והא", "אפליגו", "בה", "חדא", "זימנא"]) ∧
    (implied4705 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 5).take 4 = ["חדא", "מכלל", "דחברתה", "איתמר:"]) ∧
    (implied4705 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.DisputedOnceByImplication
