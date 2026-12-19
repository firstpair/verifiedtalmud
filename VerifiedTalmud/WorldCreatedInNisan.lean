import VerifiedTalmud.Catalog
/-! 10b:9. Inferred. Nisan. -/
namespace Talmud.WorldCreatedInNisan
open Catalog

def words : List String := ["(מכלל", "דתרוייהו", "סבירא", "להו", "בניסן", "נברא", "העולם)"]

abbrev nisan4740 : Bool := true

theorem textualCase  :
    ((words.drop 0).take 4 = ["(מכלל", "דתרוייהו", "סבירא", "להו"]) ∧
    (nisan4740 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 4).take 3 = ["בניסן", "נברא", "העולם)"]) ∧
    (nisan4740 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.WorldCreatedInNisan
