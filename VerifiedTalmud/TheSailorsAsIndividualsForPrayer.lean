import VerifiedTalmud.Catalog
/-! 17b:16. The aligned explanation treats the sailors as a proper part of the community. Count a nonempty shipboard group and the community members outside it. Hold the number outside the group fixed and include each additional sailor in both counts. This tests the explanation for this case only. -/
namespace Talmud.TheSailorsAsIndividualsForPrayer
open Catalog

def words : List String := ["הני", "נמי", "כיחידין", "דמו"]

abbrev individual1584 (aboard community : Nat) := aboard < community

theorem textualCase (sailors others : Nat) :
    ((words.drop 0).take 4 = ["הני", "נמי", "כיחידין", "דמו"]) ∧
    (0 < sailors → 0 < others → individual1584 sailors (sailors + others)) := by
  refine ⟨by decide, ?_⟩
  unfold individual1584
  omega

theorem consequence (s c n : Nat) :
    ((words.drop 2).take 2 = ["כיחידין", "דמו"]) ∧
    (individual1584 (s+n) (c+n) ↔ individual1584 s c) := by
  refine ⟨by decide, ?_⟩
  unfold individual1584
  omega

end Talmud.TheSailorsAsIndividualsForPrayer
