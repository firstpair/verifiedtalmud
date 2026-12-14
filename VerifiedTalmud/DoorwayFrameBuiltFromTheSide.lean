import VerifiedTalmud.Catalog
/-! 11b:8. The flags mark a crossbeam resting on top of the posts and posts that stand. If the beam is fixed at the side of the posts, the frame does nothing. Only a beam that rests on the posts counts, provided the posts stand; then the frame depends on the posts alone. -/
namespace Talmud.DoorwayFrameBuiltFromTheSide
open Catalog

def words : List String := ["גופא", "אמר", "רב", "חסדא", "צורת", "הפתח", "שעשאה", "מן", "הצד", "לא", "עשה", "ולא", "כלום"]

abbrev validDoorway (beamOnTop postsStand : Bool) : Bool := beamOnTop && postsStand

def inPassage (p : Person) : Bool :=
  if p = «rav-chisda» then decide ((words.drop 2).take 2 = ["רב", "חסדא"]) else
  false

theorem textualCase (p : Bool) :
    (inPassage «rav-chisda» = true ∧
     (words.drop 4).take 9 = ["צורת", "הפתח", "שעשאה", "מן", "הצד", "לא", "עשה", "ולא", "כלום"]) ∧
    (validDoorway false p = false) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

theorem consequence (p : Bool) :
    (inPassage «rav-chisda» = true ∧
     (words.drop 1).take 5 = ["אמר", "רב", "חסדא", "צורת", "הפתח"]) ∧
    (validDoorway true p = p) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

end Talmud.DoorwayFrameBuiltFromTheSide
