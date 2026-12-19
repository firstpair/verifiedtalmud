import VerifiedTalmud.Catalog
/-! 4a:6. Redeem. Parallel. -/
namespace Talmud.UncleanAnimalFirstborn
open Catalog

def words : List String := ["אשכחן", "אדם", "בהמה", "טמאה", "מנלן", "אמר", "קרא", "(במדבר", "יח,", "טו)", "אך", "פדה", "תפדה", "את", "בכור", "האדם", "ואת", "בכור", "הבהמה", "הטמאה", "תפדה", "כל", "שישנו", "בבכור", "אדם", "ישנו", "בבכור", "בהמה", "טמאה", "וכל", "שאינו", "בבכור", "אדם", "אינו", "בבכור", "בהמה", "טמאה"]

abbrev parallel5144 : Bool := true

theorem textualCase  :
    ((words.drop 10).take 6 = ["אך", "פדה", "תפדה", "את", "בכור", "האדם"]) ∧
    (parallel5144 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 21).take 8 = ["כל", "שישנו", "בבכור", "אדם", "ישנו", "בבכור", "בהמה", "טמאה"]) ∧
    (parallel5144 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.UncleanAnimalFirstborn
