import VerifiedTalmud.Catalog
/-! 27a:7. Direction 1 is outward and 0 inward. Rabba bar Rav Sheila (the catalog’s rabba-bar-sheila covers this spelling) explains the word. He reads Parbar as a contraction of the Aramaic kelapei bar, toward the outside. -/
namespace Talmud.ParbarMeansTowardTheOutside
open Catalog

def words : List String := ["מאי", "לפרבר", "אמר", "רבה", "בר", "רב", "שילא", "כמ\"ד", "כלפי", "בר"]

abbrev parbarDirection : Nat := 1
abbrev outward (direction : Nat) : Bool := direction == 1

def inPassage (p : Person) : Bool :=
  if p = «rabba-bar-sheila» then decide ((words.drop 3).take 4 = ["רבה", "בר", "רב", "שילא"]) else
  false

theorem textualCase  :
    (inPassage «rabba-bar-sheila» = true ∧
     (words.drop 0).take 2 = ["מאי", "לפרבר"]) ∧
    (outward parbarDirection = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabba-bar-sheila» = true ∧
     (words.drop 8).take 2 = ["כלפי", "בר"]) ∧
    (parbarDirection = 1 ∧ outward 0 = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ParbarMeansTowardTheOutside
