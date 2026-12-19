import VerifiedTalmud.Catalog
/-! 120a:15. The flag says whether only some dozed. Not. -/
namespace Talmud.SomeDozedEat
open Catalog

def words : List String := ["מתני׳", "ישנו", "מקצתן", "יאכלו", "כולן", "לא", "יאכלו"]

abbrev eat5692 (some : Bool) : Bool := some

theorem textualCase  :
    ((words.drop 1).take 3 = ["ישנו", "מקצתן", "יאכלו"]) ∧
    (eat5692 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 4).take 3 = ["כולן", "לא", "יאכלו"]) ∧
    (eat5692 false = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.SomeDozedEat
