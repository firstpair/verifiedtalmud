import VerifiedTalmud.Catalog
/-! 31b:14. Count each verb separately. Standing and sitting concern the parent’s designated place. Within this list distinguish restraints under reverence from positive services under honor. -/
namespace Talmud.FourRestraintsAndSixActsOfFilialHonor
open Catalog

def words : List String := ["ת\"ר", "איזהו", "מורא", "ואיזהו", "כיבוד", "מורא", "לא", "עומד", "במקומו", "ולא", "יושב", "במקומו", "ולא", "סותר", "את", "דבריו", "ולא", "מכריעו", "כיבוד", "מאכיל", "ומשקה", "מלביש", "ומכסה", "מכניס", "ומוציא"]

inductive Act where | stand | sit | contradict | takeSides | feed | giveDrink | dress | cover | leadIn | leadOut deriving DecidableEq
abbrev reverence := [Act.stand,.sit,.contradict,.takeSides]
abbrev honor := [Act.feed,.giveDrink,.dress,.cover,.leadIn,.leadOut]

theorem textualCase  :
    ((words.drop 5).take 13 = ["מורא", "לא", "עומד", "במקומו", "ולא", "יושב", "במקומו", "ולא", "סותר", "את", "דבריו", "ולא", "מכריעו"] ∧
     (words.drop 18).take 7 = ["כיבוד", "מאכיל", "ומשקה", "מלביש", "ומכסה", "מכניס", "ומוציא"]) ∧
    (honor.length = reverence.length + 2 ∧ (reverence ++ honor).Nodup) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (a : Act) :
    ((words.drop 1).take 4 = ["איזהו", "מורא", "ואיזהו", "כיבוד"] ∧
     (words.drop 18).take 7 = ["כיבוד", "מאכיל", "ומשקה", "מלביש", "ומכסה", "מכניס", "ומוציא"]) ∧
    (a ∈ reverence ↔ a ∉ honor) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

end Talmud.FourRestraintsAndSixActsOfFilialHonor
