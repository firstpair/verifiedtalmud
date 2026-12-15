import VerifiedTalmud.Catalog
/-! 116a:2. Benjamin denotes the tribe in this citation. Use a finite count of surviving lines and losses as a model of non-erasure, without assigning individual shares. Compare two losses from the same initial count. This is a consequence of the preservation criterion alone. -/
namespace Talmud.PreservingTheTribeInTheJudgesCitation
open Catalog

def words : List String := ["(שופטים", "כא,", "יז)", "ויאמרו", "ירושת", "פלטה", "לבנימן", "ולא", "ימחה", "שבט", "מישראל"]

abbrev remains74 (surviving lost : Nat) := 0 < surviving - lost

theorem textualCase (s l : Nat) :
    ((words.drop 3).take 8 = ["ויאמרו", "ירושת", "פלטה", "לבנימן", "ולא", "ימחה", "שבט", "מישראל"]) ∧
    (remains74 s l ↔ l < s) := by
  refine ⟨by decide, ?_⟩
  unfold remains74
  omega

theorem consequence (s l k : Nat) :
    ((words.drop 7).take 4 = ["ולא", "ימחה", "שבט", "מישראל"]) ∧
    (remains74 s l → k ≤ l → remains74 s k) := by
  refine ⟨by decide, ?_⟩
  unfold remains74
  omega

end Talmud.PreservingTheTribeInTheJudgesCitation
