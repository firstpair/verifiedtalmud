import VerifiedTalmud.Catalog
/-! 15b:15. He reads the name shelamim alongside shalem, linking a peace offering with a settled state. The model tests this qualification alone. The text excludes the period of acute mourning from sending the offering. The exclusion suffices without another assessment of composure. -/
namespace Talmud.ShimonOnWholenessAndMourning
open Catalog

def words : List String := ["אבל", "אינו", "משלח", "קרבנותיו", "דתניא", "ר\"ש", "אומר", "שלמים", "בזמן", "שהוא", "שלם", "ולא", "בזמן", "שהוא", "אונן"]

abbrev passesTest (settled acuteMourning : Bool) := settled && !acuteMourning

def inPassage (p : Person) : Bool :=
  if p = «shimon-bar-yochai» then decide ((words.drop 5).take 1 = ["ר\"ש"]) else
  false

theorem textualCase  :
    (inPassage «shimon-bar-yochai» = true ∧
     (words.drop 7).take 4 = ["שלמים", "בזמן", "שהוא", "שלם"]) ∧
    (passesTest true false = true ∧ passesTest false false = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (s : Bool) :
    (inPassage «shimon-bar-yochai» = true ∧
     (words.drop 11).take 4 = ["ולא", "בזמן", "שהוא", "אונן"]) ∧
    (passesTest s true = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.ShimonOnWholenessAndMourning
