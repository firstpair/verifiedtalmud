import VerifiedTalmud.Catalog
/-! 52a:9. Model the answer as a speaker and a material. The question names the object without naming the material. The expression “wick of lead” supplies the Hebrew noun for lead. -/
namespace Talmud.MattanaWickMaterial
open Catalog

def words : List String := ["גמ׳", "מאי", "פתילה", "אמר", "רב", "מתנה", "פתילה", "של", "אבר"]

def answers (speaker : Person) (material : String) :=
  decide (speaker = «rav-matenah» ∧ material = "אבר")

def inPassage (p : Person) : Bool :=
  if p = «rav-matenah» then decide ((words.drop 4).take 2 = ["רב", "מתנה"]) else
  false

theorem textualCase  :
    (inPassage «rav-matenah» = true ∧
     (words.drop 1).take 2 = ["מאי", "פתילה"]) ∧
    (answers «rav-matenah» "פתילה" = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (s : String) :
    (inPassage «rav-matenah» = true ∧
     (words.drop 3).take 6 = ["אמר", "רב", "מתנה", "פתילה", "של", "אבר"]) ∧
    (answers «rav-matenah» s = true ↔ s = "אבר") := by
  refine ⟨by decide, ?_⟩
  simp [answers]

end Talmud.MattanaWickMaterial
