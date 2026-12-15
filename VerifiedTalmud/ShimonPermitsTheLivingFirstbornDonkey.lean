import VerifiedTalmud.Catalog
/-! 10b:10. The baraita is read: while it is alive, benefit is forbidden. The flags mark Rabbi Shimon’s view and an unredeemed donkey. Rabbi Shimon permits benefit from it. -/
namespace Talmud.ShimonPermitsTheLivingFirstbornDonkey
open Catalog

def words : List String := ["אימא", "ומחיים", "אסור", "בהנאה", "ור\"ש", "מתיר"]

abbrev benefitAllowed (shimonView unredeemed : Bool) : Bool := shimonView || !unredeemed

def inPassage (p : Person) : Bool :=
  if p = «shimon-bar-yochai» then decide ((words.drop 4).take 1 = ["ור\"ש"]) else
  false

theorem textualCase  :
    (inPassage «shimon-bar-yochai» = true ∧
     (words.drop 1).take 3 = ["ומחיים", "אסור", "בהנאה"]) ∧
    (benefitAllowed false true = false ∧ benefitAllowed false false = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (u : Bool) :
    (inPassage «shimon-bar-yochai» = true ∧
     (words.drop 4).take 2 = ["ור\"ש", "מתיר"]) ∧
    (benefitAllowed true u = true) := by
  refine ⟨by decide, ?_⟩
  cases u <;> decide

end Talmud.ShimonPermitsTheLivingFirstbornDonkey
