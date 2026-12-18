import VerifiedTalmud.Catalog
/-! 11b:19. The flag records the concession. A question. -/
namespace Talmud.GrantedTheInnerAltar
open Catalog

def words : List String := ["גמ׳", "בשלמ'"]

abbrev asked2758 (granted : Bool) : Bool := granted

theorem textualCase  :
    ((words.drop 0).take 2 = ["גמ׳", "בשלמ'"]) ∧
    (asked2758 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 0).take 2 = ["גמ׳", "בשלמ'"]) ∧
    (asked2758 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.GrantedTheInnerAltar
