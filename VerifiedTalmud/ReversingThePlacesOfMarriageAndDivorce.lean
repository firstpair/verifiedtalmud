import VerifiedTalmud.Catalog
import VerifiedTalmud.RabbahAndTheTwoCurrencyTests
/-! 110b:16. The question introduces 110b:17. Let a be the value in Eretz Yisrael and b the Cappadocian value. In the two reversed cases the first opinion pays a both times. Compare the two outcomes to Rabba’s lower-value explanation in 110b:18. Equal values need no tie-breaking for this amount comparison. -/
namespace Talmud.ReversingThePlacesOfMarriageAndDivorce
open Catalog

def words : List String := ["נשא", "אשה", "כו':", "הא", "גופא", "קשיא"]

abbrev pays1669 (origin : Bool) (a b : Nat) := if origin then a else b

theorem textualCase (o : Bool) (a b : Nat) :
    ((words.drop 0).take 6 = ["נשא", "אשה", "כו':", "הא", "גופא", "קשיא"]) ∧
    ((pays1669 o a b = a ∧ pays1669 o b a = a) ↔ a = b) := by
  refine ⟨by decide, ?_⟩
  cases o <;> simp [pays1669, eq_comm]

theorem consequence (a b : Nat) :
    ((words.drop 3).take 3 = ["הא", "גופא", "קשיא"]) ∧
    ((Talmud.RabbahAndTheTwoCurrencyTests.lower a b = a ∧ Talmud.RabbahAndTheTwoCurrencyTests.lower b a = a) ↔ a ≤ b) := by
  refine ⟨by decide, ?_⟩
  unfold Talmud.RabbahAndTheTwoCurrencyTests.lower; omega

end Talmud.ReversingThePlacesOfMarriageAndDivorce
