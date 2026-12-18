import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 21a:1. Use Rami bar Avin’s pairings from 20b, as the aligned answer applies them to a purchase of tar or wax. Assume the buyer insists on the named article. The pitch and honey cases give different products. Exact performance requires matching the product purchased. -/
namespace Talmud.RamiBarAvinsDistinctionInCommerce
open Catalog

def words : List String := ["למאי", "נפקא", "מינה", "למקח", "וממכר:"]

inductive Goods1594 where | pitch | tar | honey | wax deriving DecidableEq
abbrev product1594 (pitch : Bool) := if pitch then Goods1594.tar else Goods1594.wax
abbrev origin1594 (pitch : Bool) := if pitch then Goods1594.pitch else Goods1594.honey
def inPassage (p : Person) : Bool := [«rami-b-avin»].contains p

theorem textualCase (p : Bool) :
    (inPassage «rami-b-avin» = true ∧
     (words.drop 0).take 5 = ["למאי", "נפקא", "מינה", "למקח", "וממכר:"]) ∧
    (product1594 p ≠ origin1594 p) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

theorem consequence (p q : Bool) :
    (inPassage «rami-b-avin» = true ∧
     (words.drop 3).take 2 = ["למקח", "וממכר:"]) ∧
    (product1594 p = product1594 q ↔ p = q) := by
  refine ⟨by decide, ?_⟩
  cases p <;> cases q <;> decide

end Talmud.RamiBarAvinsDistinctionInCommerce
