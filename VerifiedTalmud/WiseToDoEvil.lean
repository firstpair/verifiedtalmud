import VerifiedTalmud.Catalog
/-! 26a:7. Jeremiah 4:22; the flag says whether they were wise. Wise to do harm, not knowing to do good. -/
namespace Talmud.WiseToDoEvil
open Catalog

def words : List String := ["קרי", "עלייהו", "ריש", "גלותא", "(ירמיהו", "ד,", "כב)", "חכמים", "המה", "להרע", "ולהיטיב", "לא", "ידעו:"]

abbrev knewGood2514 (wise : Bool) : Bool := false

theorem textualCase  :
    ((words.drop 0).take 4 = ["קרי", "עלייהו", "ריש", "גלותא"]) ∧
    (knewGood2514 true = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 7).take 6 = ["חכמים", "המה", "להרע", "ולהיטיב", "לא", "ידעו:"]) ∧
    (knewGood2514 true = false ∧ knewGood2514 false = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.WiseToDoEvil
