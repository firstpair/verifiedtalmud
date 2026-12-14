import VerifiedTalmud.Catalog
/-! 72b:3. The flags record where the cutting of the signs began and where it ended. Split the act into the part done outside and the part finished inside. -/
namespace Talmud.BegunOutsideFinishedInside
open Catalog

def words : List String := ["אלא", "קשיא", "א\"ל", "הכי", "אמר", "רב", "גמדא", "משמיה", "דרבא", "כי", "קא", "מחייב", "כגון", "ששחט", "מקצת", "סימנין", "בחוץ", "וגמרן", "בפנים:"]

abbrev liable (begunOutside finishedInside : Bool) := begunOutside && finishedInside

def inPassage (p : Person) : Bool :=
  if p = «rav-gamda» then decide ((words.drop 5).take 2 = ["רב", "גמדא"]) else
  if p = «rava» then decide ((words.drop 8).take 1 = ["דרבא"]) else
  false

theorem textualCase (o i : Bool) :
    (inPassage «rav-gamda» = true ∧
     inPassage «rava» = true ∧
     (words.drop 13).take 6 = ["ששחט", "מקצת", "סימנין", "בחוץ", "וגמרן", "בפנים:"]) ∧
    (liable o i = true ↔ o = true ∧ i = true) := by
  refine ⟨by decide, ?_⟩
  cases o <;> cases i <;> decide

theorem consequence (p r w : Nat) :
    (inPassage «rav-gamda» = true ∧
     inPassage «rava» = true ∧
     (words.drop 14).take 3 = ["מקצת", "סימנין", "בחוץ"]) ∧
    (p + r = w → p ≤ w) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.BegunOutsideFinishedInside
