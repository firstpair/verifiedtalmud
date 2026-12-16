import VerifiedTalmud.Catalog
/-! 8a:3. Measure the value in units admitting equal shares. The two shares together recover the full price without physically dividing the animal. Under the same equal division used in the analogy, fixing the valuation fixes each share. -/
namespace Talmud.DividingTheValueOfTheDisputedAnimal
open Catalog

def words : List String := ["והא", "דתנן", "היו", "שנים", "רוכבין", "על", "גבי", "בהמה", "וכו'", "הכי", "נמי", "דפלגי", "לה", "הא", "אפסדוה", "בשלמא", "טהורה", "חזיא", "לבשר", "אלא", "טמאה", "הא", "אפסדוה", "אלא", "לדמי", "הכא", "נמי", "לדמי"]

abbrev equalShares104 (value share : Nat) := share + share = value

theorem textualCase (v s : Nat) :
    ((words.drop 2).take 6 = ["היו", "שנים", "רוכבין", "על", "גבי", "בהמה"] ∧
     (words.drop 13).take 2 = ["הא", "אפסדוה"] ∧
     (words.drop 23).take 2 = ["אלא", "לדמי"]) ∧
    (equalShares104 v s → v - s = s) := by
  refine ⟨by decide, ?_⟩
  unfold equalShares104
  omega

theorem consequence (v a b : Nat) :
    ((words.drop 19).take 9 = ["אלא", "טמאה", "הא", "אפסדוה", "אלא", "לדמי", "הכא", "נמי", "לדמי"]) ∧
    (equalShares104 v a → equalShares104 v b → a = b) := by
  refine ⟨by decide, ?_⟩
  unfold equalShares104
  omega

end Talmud.DividingTheValueOfTheDisputedAnimal
