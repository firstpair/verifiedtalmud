import VerifiedTalmud.Catalog
/-! 88b:9. The baraita adds coal dust, stibium and shavings from chiseling: three. The flag marks the opinion of “some say”. Some say arsenic too, making four. -/
namespace Talmud.SubstancesAddedForCoveringBlood
open Catalog

def words : List String := ["תנא", "הוסיפו", "עליהן", "השחור", "והכחול", "ונקרת", "פיסולין", "ויש", "אומרים", "אף", "הזרניך"]

abbrev added (yeshOmrim : Bool) : Nat := if yeshOmrim then 4 else 3

theorem textualCase  :
    ((words.drop 3).take 4 = ["השחור", "והכחול", "ונקרת", "פיסולין"]) ∧
    (added false = 3) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 7).take 4 = ["ויש", "אומרים", "אף", "הזרניך"]) ∧
    (added true = 4 ∧ added true = added false + 1) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.SubstancesAddedForCoveringBlood
