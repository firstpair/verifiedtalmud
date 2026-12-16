import VerifiedTalmud.Catalog
/-! 117b:21. The list records only these two acts, in their stated order. Each cup carrying both listed acts must be the fourth. The model leaves other rites outside the list. -/
namespace Talmud.TheFourthCupAndTheSongBlessing
open Catalog

def words : List String := ["רביעי", "גומר", "עליו", "את", "ההלל", "ואומר", "עליו", "ברכת", "השיר:"]

abbrev rites355 (cup : Nat) := if cup = 4 then ["finish Hallel","song blessing"] else []

theorem textualCase  :
    ((words.drop 0).take 9 = ["רביעי", "גומר", "עליו", "את", "ההלל", "ואומר", "עליו", "ברכת", "השיר:"]) ∧
    (rites355 4 = ["finish Hallel","song blessing"]) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (n : Nat) :
    ((words.drop 1).take 8 = ["גומר", "עליו", "את", "ההלל", "ואומר", "עליו", "ברכת", "השיר:"]) ∧
    ((rites355 n).length = 2 ↔ n = 4) := by
  refine ⟨by decide, ?_⟩
  unfold rites355; split <;> simp_all

end Talmud.TheFourthCupAndTheSongBlessing
