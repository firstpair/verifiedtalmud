import VerifiedTalmud.Catalog
import VerifiedTalmud.ZavaAndTheSpacedGorings
/-! 23b:19. The opening on 24a argues from spaced to successive gorings. At three qualifying incidents on one day, the two threshold tests diverge. Each counted day has at least one incident. Test the thresholds for forewarning without deciding which event first incurs the higher payment. -/
namespace Talmud.MeirsArgumentFromSpacedIncidents
open Catalog

def words : List String := ["ור\"מ", "מ\"ט", "דתניא", "א\"ר", "מאיר"]

abbrev premise1344 := Talmud.ZavaAndTheSpacedGorings.paragraph1
abbrev byCount1344 (incidents : Nat) := 3 ≤ incidents
abbrev byDays1344 (days : Nat) := 3 ≤ days

def inPassage (p : Person) : Bool :=
  if p = «rabbi-meir» then decide ((words.drop 4).take 1 = ["מאיר"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-meir» = true ∧
     (words.drop 0).take 2 = ["ור\"מ", "מ\"ט"]) ∧
    (premise1344.take 5 = ["ריחק","נגיחותיו","חייב","קירב","נגיחותיו"] ∧ byCount1344 3 ∧ ¬ byDays1344 1) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (days incidents : Nat) :
    (inPassage «rabbi-meir» = true ∧
     (words.drop 2).take 3 = ["דתניא", "א\"ר", "מאיר"]) ∧
    (days ≤ incidents → byDays1344 days → byCount1344 incidents) := by
  refine ⟨by decide, ?_⟩
  unfold byDays1344 byCount1344
  omega

end Talmud.MeirsArgumentFromSpacedIncidents
