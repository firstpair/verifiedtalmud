import VerifiedTalmud.Catalog
/-! 28a:8. The flag says whether a term of “being” is written. “It shall be”, which makes the requirement indispensable. -/
namespace Talmud.BeingMakesTheBranchesIndispensable
open Catalog

def words : List String := ["גמ׳", "מ\"ט", "הויה", "כתיב", "בהו"]

abbrev indispensable2432 (hawaya : Bool) : Bool := hawaya

theorem textualCase  :
    ((words.drop 1).take 1 = ["מ\"ט"]) ∧
    (indispensable2432 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 2).take 3 = ["הויה", "כתיב", "בהו"]) ∧
    (indispensable2432 true = true ∧ indispensable2432 false = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.BeingMakesTheBranchesIndispensable
