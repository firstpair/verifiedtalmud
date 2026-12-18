import VerifiedTalmud.Catalog
/-! 71b:16. The flag says whether he forbids her the house of feasting. Granted for the house of feasting. -/
namespace Talmud.HouseOfFeasting
open Catalog

def words : List String := ["המדיר", "את", "אשתו", "וכו':", "בשלמא", "לבית", "המשתה"]

abbrev mustDivorce2609 (forbidsFeasting : Bool) : Bool := forbidsFeasting

theorem textualCase  :
    ((words.drop 0).take 3 = ["המדיר", "את", "אשתו"]) ∧
    (mustDivorce2609 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 4).take 3 = ["בשלמא", "לבית", "המשתה"]) ∧
    (mustDivorce2609 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.HouseOfFeasting
