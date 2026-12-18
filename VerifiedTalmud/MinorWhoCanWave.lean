import VerifiedTalmud.Catalog
/-! 42a:8. The flag says whether he can wave. Yes. -/
namespace Talmud.MinorWhoCanWave
open Catalog

def words : List String := ["קטן", "היודע", "לנענע", "חייב", "בלולב:"]

abbrev obligated3038 (canWave : Bool) : Bool := canWave

theorem textualCase  :
    ((words.drop 0).take 3 = ["קטן", "היודע", "לנענע"]) ∧
    (obligated3038 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 3).take 2 = ["חייב", "בלולב:"]) ∧
    (obligated3038 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.MinorWhoCanWave
