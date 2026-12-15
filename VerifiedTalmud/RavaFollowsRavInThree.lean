import VerifiedTalmud.Catalog
/-! 5b:13. The flags mark one of the three cases and a lenient ruling. Rava follows Rav in these three cases. Same flags. Lenient or stringent, the outcome is the same. -/
namespace Talmud.RavaFollowsRavInThree
open Catalog

def words : List String := ["ואמר", "רבא", "הלכתא", "כותיה", "דרב", "בהני", "תלת", "בין", "לקולא", "בין", "לחומרא"]

abbrev followRav (oneOfThree lenient : Bool) : Bool := oneOfThree || (oneOfThree && lenient)

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 1).take 1 = ["רבא"]) else
  if p = «rav» then decide ((words.drop 4).take 1 = ["דרב"]) else
  false

theorem textualCase (o l : Bool) :
    (inPassage «rava» = true ∧
     inPassage «rav» = true ∧
     (words.drop 2).take 5 = ["הלכתא", "כותיה", "דרב", "בהני", "תלת"]) ∧
    (followRav o l = true → o = true) := by
  refine ⟨by decide, ?_⟩
  cases o <;> cases l <;> decide

theorem consequence (o : Bool) :
    (inPassage «rava» = true ∧
     inPassage «rav» = true ∧
     (words.drop 7).take 4 = ["בין", "לקולא", "בין", "לחומרא"]) ∧
    (followRav o true = followRav o false) := by
  refine ⟨by decide, ?_⟩
  cases o <;> decide

end Talmud.RavaFollowsRavInThree
