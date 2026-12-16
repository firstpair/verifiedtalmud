import VerifiedTalmud.Catalog
/-! 42b:15. The continuation on 43a locates the written names on the tablets in the Ark. Represent each designation by an identifier. The principal one is explicit. Every listed appellation falls within the explanation, even when the list contains several distinct identifiers. -/
namespace Talmud.TheNameAndItsAppellations
open Catalog

def words : List String := ["ואתם", "אי", "אתם", "כן", "כו'", "וכל", "כך", "למה", "מפני", "שהשם", "וכל", "כינויו"]

abbrev included285 (main : Nat) (aliases : List Nat) (x : Nat) := x = main ∨ x ∈ aliases

theorem textualCase (m : Nat) (xs : List Nat) :
    ((words.drop 8).take 4 = ["מפני", "שהשם", "וכל", "כינויו"]) ∧
    (included285 m xs m) := by
  refine ⟨by decide, ?_⟩
  exact Or.inl rfl

theorem consequence (m x : Nat) (xs : List Nat) :
    ((words.drop 10).take 2 = ["וכל", "כינויו"]) ∧
    (x ∈ xs → included285 m xs x) := by
  refine ⟨by decide, ?_⟩
  intro hx; exact Or.inr hx

end Talmud.TheNameAndItsAppellations
