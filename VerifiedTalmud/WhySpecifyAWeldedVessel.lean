import VerifiedTalmud.Catalog
/-! 52a:19. Model the objection as a demand for a distinguishing feature. The flags record whether the proposed explanation would raise a dilemma, not legal outcomes. The test concerns explanatory scope only. The question itself does not decide the underlying vessel law. -/
namespace Talmud.WhySpecifyAWeldedVessel
open Catalog

def words : List String := ["מאי", "איריא", "דקא", "מיבעיא", "ליה", "ריתך", "כלי", "תיבעי", "ליה", "עשה"]

abbrev discriminates73 (welded newVessel : Bool) := welded = true ∧ newVessel = false

theorem textualCase (w : Bool) :
    ((words.drop 0).take 7 = ["מאי", "איריא", "דקא", "מיבעיא", "ליה", "ריתך", "כלי"] ∧
     (words.drop 7).take 3 = ["תיבעי", "ליה", "עשה"]) ∧
    (¬ discriminates73 w true) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

theorem consequence (n : Bool) :
    ((words.drop 5).take 5 = ["ריתך", "כלי", "תיבעי", "ליה", "עשה"]) ∧
    (discriminates73 true n ↔ n = false) := by
  refine ⟨by decide, ?_⟩
  cases n <;> decide

end Talmud.WhySpecifyAWeldedVessel
