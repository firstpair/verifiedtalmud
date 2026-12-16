import VerifiedTalmud.Catalog
/-! 71a:1. The translation supplies the wedding story. The recipient tests whether he can consecrate the property. Model that power as a necessary condition for a genuine gift. The attempted circumvention of the vow fails the stated test if the recipient cannot dispose of the property. The converse is left open. -/
namespace Talmud.TheTestOfTheBeitHoronGift
open Catalog

def words : List String := ["מעשה", "דבית", "חורון:"]

abbrev compatible659 (gift power : Bool) := !gift || power

theorem textualCase (p : Bool) :
    ((words.drop 0).take 3 = ["מעשה", "דבית", "חורון:"]) ∧
    (compatible659 true p = true ↔ p = true) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

theorem consequence (g : Bool) :
    ((words.drop 0).take 3 = ["מעשה", "דבית", "חורון:"]) ∧
    (compatible659 g false = true ↔ g = false) := by
  refine ⟨by decide, ?_⟩
  cases g <;> decide

end Talmud.TheTestOfTheBeitHoronGift
