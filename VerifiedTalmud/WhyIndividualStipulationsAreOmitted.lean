import VerifiedTalmud.Catalog
import VerifiedTalmud.ManureSeasonWindow
import VerifiedTalmud.RescueValueBalance
/-! 81b:24. The plural answer excludes individual opinions. Test the two preceding positions separately using the models for 81b:21 and 81b:22–23. The reply itself names neither sage. -/
namespace Talmud.WhyIndividualStipulationsAreOmitted
open Catalog

def words : List String := ["ביחידאי", "לא", "קאמרינן"]

abbrev list1484 (consensus : Prop) (caseApplies : Prop) := consensus ∧ caseApplies
def inPassage (p : Person) : Bool := [«rabbi-yehudah-b-ilai»,«rabbi-yishmael-b-yohanan-b-berokah»].contains p

theorem textualCase (d : Nat) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 0).take 3 = ["ביחידאי", "לא", "קאמרינן"]) ∧
    (Talmud.ManureSeasonWindow.test «rabbi-yehudah-b-ilai» d d ∧ ¬list1484 False (Talmud.ManureSeasonWindow.test «rabbi-yehudah-b-ilai» d d)) := by
  refine ⟨by decide, ?_⟩
  simp [list1484,Talmud.ManureSeasonWindow.test]

theorem consequence (l r : Nat) (c : Prop) :
    (inPassage «rabbi-yishmael-b-yohanan-b-berokah» = true ∧
     (words.drop 0).take 3 = ["ביחידאי", "לא", "קאמרינן"]) ∧
    (Talmud.RescueValueBalance.test «rabbi-yishmael-b-yohanan-b-berokah» (l+r) l r ∧ (list1484 c (Talmud.RescueValueBalance.test «rabbi-yishmael-b-yohanan-b-berokah» (l+r) l r) ↔ c)) := by
  refine ⟨by decide, ?_⟩
  simp [list1484,Talmud.RescueValueBalance.test]

end Talmud.WhyIndividualStipulationsAreOmitted
