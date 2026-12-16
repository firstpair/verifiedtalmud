import VerifiedTalmud.Catalog
/-! 22b:15. Record back, interior, rim, ear and handles in that order. The back flag represents exposure to the liquids in the teaching. Impurity of the interior reaches the entire vessel. This makes additional exposure of the back redundant. -/
namespace Talmud.TheRimAndTheBackOfTheVessel
open Catalog

def words : List String := ["כדתנן", "כלי", "שנטמא", "אחוריו", "במשקין", "אחוריו", "טמאין", "תוכו", "אוגנו", "אזנו", "וידיו", "טהורין", "נטמא", "תוכו", "כולו", "טמא:"]

abbrev impurity104 (inside back : Bool) := (inside || back, inside, inside, inside, inside)

theorem textualCase (i b : Bool) :
    ((words.drop 1).take 11 = ["כלי", "שנטמא", "אחוריו", "במשקין", "אחוריו", "טמאין", "תוכו", "אוגנו", "אזנו", "וידיו", "טהורין"]) ∧
    (impurity104 i b = (true,false,false,false,false) ↔ i = false ∧ b = true) := by
  refine ⟨by decide, ?_⟩
  cases i <;> cases b <;> decide

theorem consequence (i : Bool) :
    ((words.drop 5).take 2 = ["אחוריו", "טמאין"] ∧
     (words.drop 12).take 4 = ["נטמא", "תוכו", "כולו", "טמא:"]) ∧
    (impurity104 i true = impurity104 i false ↔ i = true) := by
  refine ⟨by decide, ?_⟩
  cases i <;> decide

end Talmud.TheRimAndTheBackOfTheVessel
