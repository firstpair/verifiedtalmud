import VerifiedTalmud.Catalog
/-! 12b:13. Taught. Obvious. -/
namespace Talmud.DivorcedWifesFind
open Catalog

def words : List String := ["מציאת", "אשתו:", "גירשה", "פשיטא"]

abbrev obvious4883 : Bool := true

theorem textualCase  :
    ((words.drop 0).take 2 = ["מציאת", "אשתו:"]) ∧
    (obvious4883 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 2).take 2 = ["גירשה", "פשיטא"]) ∧
    (obvious4883 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.DivorcedWifesFind
