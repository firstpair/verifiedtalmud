import VerifiedTalmud.Catalog
import VerifiedTalmud.MajorityTipsTheScale
/-! 40a:21. Join the introductory words to the opening clause of the anonymous teaching on 40b:1. It describes how to view oneself. Use the continuation’s model in which one good act adds one merit and one wrongdoing adds one debt. Either can decide the outcome in its own direction precisely at equality. -/
namespace Talmud.AlwaysBeginFromAnEvenBalance
open Catalog

def words : List String := ["ת\"ר", "לעולם"]

abbrev continuation1672 := Talmud.MajorityTipsTheScale.paragraph1

theorem textualCase  :
    ((words.drop 0).take 2 = ["ת\"ר", "לעולם"]) ∧
    ((words ++ continuation1672.take 8).drop 1 = ["לעולם","יראה","אדם","עצמו","כאילו","חציו","חייב","וחציו","זכאי"]) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (m d : Nat) :
    ((words.drop 0).take 2 = ["ת\"ר", "לעולם"]) ∧
    ((d < m+1 ∧ m < d+1) ↔ m = d) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.AlwaysBeginFromAnEvenBalance
