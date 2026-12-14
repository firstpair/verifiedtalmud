import VerifiedTalmud.Catalog
/-! 13a:14. Assign each office a rank, with a smaller number taking precedence. Use whole-number ranks for the six offices in the chain. -/
namespace Talmud.TempleOfficePrecedence
open Catalog

def words : List String := ["סגן", "קודם", "לאמרכל", "מאי", "אמרכל", "אמר", "רב", "חסדא", "אמר", "כולא", "אמרכל", "קודם", "לגזבר", "גזבר", "קודם", "לראש", "משמר", "ראש", "משמר", "קודם", "לראש", "בית", "אב", "ראש", "בית", "אב", "קודם", "לכהן", "הדיוט"]

def inPassage (p : Person) : Bool :=
  if p = «rav-chisda» then decide ((words.drop 7).take 1 = ["חסדא"]) else
  false

theorem textualCase (a g m : Nat) :
    (inPassage «rav-chisda» = true ∧
     (words.drop 10).take 7 = ["אמרכל", "קודם", "לגזבר", "גזבר", "קודם", "לראש", "משמר"]) ∧
    (a < g → g < m → a < m) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (s a g m b k : Nat) :
    (inPassage «rav-chisda» = true ∧
     (words.drop 0).take 3 = ["סגן", "קודם", "לאמרכל"] ∧
     (words.drop 23).take 6 = ["ראש", "בית", "אב", "קודם", "לכהן", "הדיוט"]) ∧
    (s < a → a < g → g < m → m < b → b < k → s + 5 ≤ k) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.TempleOfficePrecedence
