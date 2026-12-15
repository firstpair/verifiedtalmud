import VerifiedTalmud.Catalog
/-! 5b:1–2. The first input marks reading on a threshold, the second how many handbreadths above the public domain the scroll still is. From the threshold he rolls it back; from the roof he rolls it back only while it is more than ten handbreadths up, otherwise he turns it over on its writing. The first flag marks an inclined wall, the second that the object is a scroll. A scroll comes to rest on an inclined wall, but water does not; it keeps flowing. -/
namespace Talmud.ScrollSlippingFromTheReader
open Catalog

def paragraph1 : List String := ["היה", "קורא", "בספר", "על", "האיסקופה", "ונתגלגל", "הספר", "מידו", "גוללו", "אצלו", "היה", "קורא", "בראש", "הגג", "ונתגלגל", "הספר", "מידו", "עד", "שלא", "הגיע", "לי'", "טפחים", "גוללו", "אצלו", "משהגיע", "לי'", "טפחים", "הופכו", "על", "הכתב", "והוינן", "בה", "אמאי", "הופכו", "על", "הכתב", "הא", "לא", "נח"]
def paragraph2 : List String := ["ואמר", "רבא", "בכותל", "משופע", "אימור", "דאמר", "רבא", "בספר", "דעביד", "דנייח", "מים", "מי", "עבידי", "דנייחי"]

def words : List String := paragraph1 ++ paragraph2
abbrev rollBack (onThreshold : Bool) (handbreadthsAbove : Nat) : Bool := onThreshold || decide (10 < handbreadthsAbove)
abbrev comesToRest (inclinedWall isBook : Bool) : Bool := inclinedWall && isBook

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 39).take 2 = ["ואמר", "רבא"]) else
  false

theorem textualCase  :
    (inPassage «rava» = true ∧
     (words.drop 27).take 3 = ["הופכו", "על", "הכתב"]) ∧
    (rollBack true 0 = true ∧ rollBack false 12 = true ∧ rollBack false 5 = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (i : Bool) :
    (inPassage «rava» = true ∧
     (words.drop 49).take 4 = ["מים", "מי", "עבידי", "דנייחי"]) ∧
    (comesToRest i false = false) := by
  refine ⟨by decide, ?_⟩
  cases i <;> decide

end Talmud.ScrollSlippingFromTheReader
