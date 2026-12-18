import VerifiedTalmud.Catalog
import VerifiedTalmud.ConditionalTender
/-! 75a:1. Rava’s inference from Hillel’s ordinance continues from 74b:19. The first reading excludes both refusal and absence before the ordinance. Test Rava’s inference against the next objection. Both versions explain Hillel’s intervention in the absence case but disagree on refusal. -/
namespace Talmud.TheInferenceFromHillelsOrdinance
open Catalog

def words : List String := ["מכלל", "דבעלמא", "נתינה", "בעל", "כרחיה", "לא", "הויא", "נתינה"]

abbrev ordinary1659 := Talmud.ConditionalTender.ordinary «rava»
def inPassage (p : Person) : Bool := [«rava»,«hillel»].contains p

theorem textualCase  :
    (inPassage «rava» = true ∧
     inPassage «hillel» = true ∧
     (words.drop 0).take 8 = ["מכלל", "דבעלמא", "נתינה", "בעל", "כרחיה", "לא", "הויא", "נתינה"]) ∧
    (¬ordinary1659 false .refused ∧ ¬ordinary1659 false .absent) := by
  refine ⟨by decide, ?_⟩
  simp [ordinary1659,Talmud.ConditionalTender.ordinary]

theorem consequence  :
    (inPassage «rava» = true ∧
     inPassage «hillel» = true ∧
     (words.drop 2).take 6 = ["נתינה", "בעל", "כרחיה", "לא", "הויא", "נתינה"]) ∧
    (Talmud.ConditionalTender.explains «hillel» (ordinary1659 false) ∧ Talmud.ConditionalTender.explains «hillel» (ordinary1659 true) ∧ ¬(ordinary1659 false .refused ↔ ordinary1659 true .refused)) := by
  refine ⟨by decide, ?_⟩
  exact ⟨Talmud.ConditionalTender.both_fit false, Talmud.ConditionalTender.both_fit true, (Talmud.ConditionalTender.distinguishing_case .refused).2 rfl⟩

end Talmud.TheInferenceFromHillelsOrdinance
