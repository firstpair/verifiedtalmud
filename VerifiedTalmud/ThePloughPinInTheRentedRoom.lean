import VerifiedTalmud.Catalog
/-! 86a:3. Rabba bar bar Hana gives an example in which the owner stores a pin that the tenant cannot move on Shabbat. This tests only the fixed storage rationale. Other ways of retaining a right of use remain open. -/
namespace Talmud.ThePloughPinInTheRentedRoom
open Catalog

def words : List String := ["רבה", "בר", "בר", "חנה", "אמר", "כגון", "יתד", "של", "מחרישה"]

abbrev fixed604 (ownerStores tenantCanRemove : Bool) := ownerStores && !tenantCanRemove

def inPassage (p : Person) : Bool :=
  if p = «rabbah-bar-bar-chanah» then decide ((words.drop 0).take 4 = ["רבה", "בר", "בר", "חנה"]) else
  false

theorem textualCase  :
    (inPassage «rabbah-bar-bar-chanah» = true ∧
     (words.drop 0).take 9 = ["רבה", "בר", "בר", "חנה", "אמר", "כגון", "יתד", "של", "מחרישה"]) ∧
    (fixed604 true false = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (p : Bool) :
    (inPassage «rabbah-bar-bar-chanah» = true ∧
     (words.drop 5).take 4 = ["כגון", "יתד", "של", "מחרישה"]) ∧
    (fixed604 p false ≠ fixed604 p true ↔ p = true) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

end Talmud.ThePloughPinInTheRentedRoom
