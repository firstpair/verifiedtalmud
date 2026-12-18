import VerifiedTalmud.Catalog
/-! 25b:5. The flags say whether the intentional sin incurs karet and the unwitting a sin offering. The same: the provisional guilt offering is limited to such sins. -/
namespace Talmud.KaretAndSinOfferingAnalogy
open Catalog

def words : List String := ["מה", "להלן", "שזדונו", "כרת", "ושגגתו", "חטאת", "אף", "כאן", "דבר", "שזדונו", "כרת", "ושגגתו", "חטאת:"]

abbrev applies2464 (karet sinOffering : Bool) : Bool := karet && sinOffering

theorem textualCase (k s : Bool) :
    ((words.drop 0).take 6 = ["מה", "להלן", "שזדונו", "כרת", "ושגגתו", "חטאת"]) ∧
    (applies2464 k s = true ↔ k = true ∧ s = true) := by
  refine ⟨by decide, ?_⟩
  cases k <;> cases s <;> decide

theorem consequence  :
    ((words.drop 6).take 7 = ["אף", "כאן", "דבר", "שזדונו", "כרת", "ושגגתו", "חטאת:"]) ∧
    (applies2464 true false = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.KaretAndSinOfferingAnalogy
