import VerifiedTalmud.Catalog
/-! 110a:21. The verse is read to require awareness of the act itself. This test isolates that condition from the other requirements of an offering. The same result can be produced with or without awareness. Only the purposeful case satisfies this reading. -/
namespace Talmud.PurposefulActionInTheOffering
open Catalog

def words : List String := ["דבר", "אחר", "לרצונכם", "תזבחהו", "לרצונכם", "זבחו", "לדעתכם", "זבחו"]

abbrev purposeful353 (occurred intended : Bool) := occurred && intended

theorem textualCase (i : Bool) :
    ((words.drop 2).take 6 = ["לרצונכם", "תזבחהו", "לרצונכם", "זבחו", "לדעתכם", "זבחו"]) ∧
    (purposeful353 true i = true ↔ i = true) := by
  refine ⟨by decide, ?_⟩
  cases i <;> decide

theorem consequence  :
    ((words.drop 6).take 2 = ["לדעתכם", "זבחו"]) ∧
    (purposeful353 true true ≠ purposeful353 true false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.PurposefulActionInTheOffering
