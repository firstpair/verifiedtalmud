import VerifiedTalmud.Catalog
/-! 40a:12. Separate the owner whose life is redeemed from the injured party whose valuation determines payment. Use the same monetary units for both assessments. Equal valuations conceal the difference between the tests. -/
namespace Talmud.TheRedemptionAndItsValuation
open Catalog

def words : List String := ["ורבנן", "אין", "פדיון", "נפשו", "כתיב", "מיהו", "כי", "שיימינן", "בדניזק", "שיימינן"]

abbrev ransom (_owner victim : Nat) := victim

theorem textualCase (a b v : Nat) :
    ((words.drop 2).take 3 = ["פדיון", "נפשו", "כתיב"] ∧
     (words.drop 6).take 4 = ["כי", "שיימינן", "בדניזק", "שיימינן"]) ∧
    (ransom a v = ransom b v) := by
  refine ⟨by decide, ?_⟩
  rfl

theorem consequence (a v : Nat) :
    ((words.drop 8).take 2 = ["בדניזק", "שיימינן"]) ∧
    (ransom a v = a ↔ a = v) := by
  refine ⟨by decide, ?_⟩
  unfold ransom
  omega

end Talmud.TheRedemptionAndItsValuation
