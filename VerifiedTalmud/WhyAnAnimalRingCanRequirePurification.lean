import VerifiedTalmud.Catalog
import VerifiedTalmud.AnimalRingsAndWeldedJoints
/-! 52a:17. The statement of purity continues at 52b:1. In the first reply at 52b:2 the ring previously served as a human ornament. Test the effect of that history while holding present use fixed. Compare the following explanations on 52b. One asks about former adornment and the other about use by a person leading the animal. -/
namespace Talmud.WhyAnAnimalRingCanRequirePurification
open Catalog

def words : List String := ["ומזין", "עליהן", "וטובלן", "במקומן:", "למימרא", "דבני", "קבולי", "טומאה", "נינהו", "והתנן", "טבעת", "אדם", "טמאה", "וטבעת", "בהמה", "וכלים", "ושאר", "כל", "הטבעו'"]

abbrev susceptible1722 := Talmud.AnimalRingsAndWeldedJoints.susceptible

theorem textualCase (p : Bool) :
    ((words.drop 4).take 5 = ["למימרא", "דבני", "קבולי", "טומאה", "נינהו"] ∧
     (words.drop 10).take 3 = ["טבעת", "אדם", "טמאה"]) ∧
    (susceptible1722 true p false = true ∧ susceptible1722 false p false = false) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

theorem consequence (h p : Bool) :
    ((words.drop 0).take 4 = ["ומזין", "עליהן", "וטובלן", "במקומן:"] ∧
     (words.drop 13).take 3 = ["וטבעת", "בהמה", "וכלים"]) ∧
    (susceptible1722 h p true ≠ susceptible1722 h p false ↔ h ≠ p) := by
  refine ⟨by decide, ?_⟩
  cases h <;> cases p <;> decide

end Talmud.WhyAnAnimalRingCanRequirePurification
