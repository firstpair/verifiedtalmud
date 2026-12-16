import VerifiedTalmud.Catalog
/-! 106b:6. Count half-month slots from the second half of Kislev in the stated sequence. The first half of Shevat closes winter and the second opens cold. Each listed season has a half, a whole and a half month. The final three occupy twelve slots through the first half of Tishrei. -/
namespace Talmud.HalfMonthBoundariesFromKislevToTishrei
open Catalog

def words : List String := ["חצי", "כסליו", "טבת", "וחצי", "שבט", "חורף", "חצי", "שבט", "אדר", "וחצי", "ניסן", "קור", "חצי", "ניסן", "אייר", "וחצי", "סיון", "קציר", "חצי", "סיון", "תמוז", "וחצי", "אב", "קיץ", "חצי", "אב", "אלול", "וחצי", "תשרי", "חום"]

abbrev period160 (i t : Nat) := 4*i ≤ t ∧ t < 4*i+4

theorem textualCase (t : Nat) :
    ((words.drop 0).take 6 = ["חצי", "כסליו", "טבת", "וחצי", "שבט", "חורף"] ∧
     (words.drop 6).take 6 = ["חצי", "שבט", "אדר", "וחצי", "ניסן", "קור"]) ∧
    ((period160 0 t ∧ period160 1 (t+1)) ↔ t = 3) := by
  refine ⟨by decide, ?_⟩
  unfold period160
  omega

theorem consequence (t : Nat) :
    ((words.drop 12).take 6 = ["חצי", "ניסן", "אייר", "וחצי", "סיון", "קציר"] ∧
     (words.drop 18).take 6 = ["חצי", "סיון", "תמוז", "וחצי", "אב", "קיץ"] ∧
     (words.drop 24).take 6 = ["חצי", "אב", "אלול", "וחצי", "תשרי", "חום"]) ∧
    ((period160 2 t ∨ period160 3 t ∨ period160 4 t) ↔ 8 ≤ t ∧ t < 20) := by
  refine ⟨by decide, ?_⟩
  unfold period160
  omega

end Talmud.HalfMonthBoundariesFromKislevToTishrei
