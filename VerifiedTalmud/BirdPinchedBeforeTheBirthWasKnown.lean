import VerifiedTalmud.Catalog
/-! 26b:13. Flags: the bird came for a doubt, it was already pinched. It is forbidden even for benefit. It came for a doubt from the start; known before pinching, the bird would be brought for a certain obligation and is not forbidden on this ground. -/
namespace Talmud.BirdPinchedBeforeTheBirthWasKnown
open Catalog

def words : List String := ["אם", "משנמלקה", "נודע", "שילדה", "אסורה", "אפילו", "בהנאה", "שעל", "הספק", "באה", "מתחלתה", "כפרה", "ספיקה", "והלכה", "לה:"]

abbrev forbidden (cameInDoubt pinched : Bool) : Bool := cameInDoubt && pinched

theorem textualCase  :
    ((words.drop 0).take 7 = ["אם", "משנמלקה", "נודע", "שילדה", "אסורה", "אפילו", "בהנאה"]) ∧
    (forbidden true true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 7).take 4 = ["שעל", "הספק", "באה", "מתחלתה"]) ∧
    (forbidden true false = false ∧ forbidden false true = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.BirdPinchedBeforeTheBirthWasKnown
