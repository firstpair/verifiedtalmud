import VerifiedTalmud.Catalog
/-! 10a:12. The flag says whether he is engaged in it. Not. -/
namespace Talmud.WhileEngagedInIt
open Catalog

def words : List String := ["לא", "קשיא", "הא", "בעידנא", "דעסיק", "בה", "הא", "בעידנא", "דלא", "עסיק", "בה"]

abbrev protects3606 (engaged : Bool) : Bool := engaged

theorem textualCase  :
    ((words.drop 0).take 6 = ["לא", "קשיא", "הא", "בעידנא", "דעסיק", "בה"]) ∧
    (protects3606 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 6).take 5 = ["הא", "בעידנא", "דלא", "עסיק", "בה"]) ∧
    (protects3606 false = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.WhileEngagedInIt
