import VerifiedTalmud.Catalog
/-! 81b:2–3. Thanks and peace offerings, which come by vow and gift like the burnt offering, and the guilt offering, which needs four placements like it: three offerings. The firstborn, the animal tithe and the Paschal offering, which resemble the burnt offering in neither way: three more. -/
namespace Talmud.BloodBloodIncludesFirstbornTitheAndPesach
open Catalog

def paragraph2 : List String := ["מרבה", "אני", "תודה", "ושלמים", "שבאין", "בנדר", "ונדבה", "כמותה", "מנין", "לרבות", "את", "האשם"]
def paragraph3 : List String := ["מרבה", "אני", "את", "האשם", "שטעון", "מתן", "ד'", "כמותו", "בכור", "ומעשר", "ופסח", "מנין", "ת\"ל", "דם", "דם"]

def words : List String := paragraph2 ++ paragraph3
abbrev byLikeness : List String := ["thanks offering", "peace offering", "guilt offering"]
abbrev bySecondBlood : List String := ["firstborn", "animal tithe", "Paschal offering"]

theorem textualCase  :
    ((words.drop 0).take 8 = ["מרבה", "אני", "תודה", "ושלמים", "שבאין", "בנדר", "ונדבה", "כמותה"]) ∧
    (byLikeness.length = 3 ∧ "guilt offering" ∈ byLikeness) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 20).take 4 = ["בכור", "ומעשר", "ופסח", "מנין"]) ∧
    (bySecondBlood.length = 3 ∧ (byLikeness ++ bySecondBlood).length = 6) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.BloodBloodIncludesFirstbornTitheAndPesach
