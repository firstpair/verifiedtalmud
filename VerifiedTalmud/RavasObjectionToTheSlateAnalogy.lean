import VerifiedTalmud.Catalog
import VerifiedTalmud.GuarantorAfterTheSigning
/-! 20b:19. Rava’s answer continues at 21a:1. Allow special knowledge for the elder, with no independent evidence of transfer in the comparison case. This is a counterexample to the proposed inference. Use the next folio’s two sufficient grounds. Independent evidence through a guarantor signature makes the knowledge distinction immaterial in this model. -/
namespace Talmud.RavasObjectionToTheSlateAnalogy
open Catalog

def words : List String := ["אמר", "רבא", "ומאי", "קושיא", "דילמא"]

abbrev transfer1387 := Talmud.GuarantorAfterTheSigning.transfersDocument
abbrev continuation1387 := Talmud.GuarantorAfterTheSigning.paragraph1

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 1).take 1 = ["רבא"]) else
  false

theorem textualCase  :
    (inPassage «rava» = true ∧
     (words.drop 0).take 5 = ["אמר", "רבא", "ומאי", "קושיא", "דילמא"]) ∧
    (continuation1387 = ["זקן","שאני","דידע","לאקנויי"] ∧ transfer1387 true false = true ∧ transfer1387 false false = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (g : Bool) :
    (inPassage «rava» = true ∧
     (words.drop 2).take 3 = ["ומאי", "קושיא", "דילמא"]) ∧
    (transfer1387 true g ≠ transfer1387 false g ↔ g = false) := by
  refine ⟨by decide, ?_⟩
  cases g <;> decide

end Talmud.RavasObjectionToTheSlateAnalogy
