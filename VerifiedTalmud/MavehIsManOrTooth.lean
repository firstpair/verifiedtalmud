import VerifiedTalmud.Catalog
/-! 3b:13. The first flag selects Rav’s view, the second the category of Man. Rav says Maveh is Man. The flags are as before. Shmuel says Maveh is Eating, the tooth, not Man. -/
namespace Talmud.MavehIsManOrTooth
open Catalog

def words : List String := ["המבעה", "וההבער", "כו':", "מאי", "מבעה", "רב", "אמר", "מבעה", "זה", "אדם", "ושמואל", "אמר", "מבעה", "זה", "השן"]

abbrev mavehMeans (ravView isMan : Bool) := ravView == isMan

def inPassage (p : Person) : Bool :=
  if p = «rav» then decide ((words.drop 5).take 3 = ["רב", "אמר", "מבעה"]) else
  if p = «shmuel-(amora)» then decide ((words.drop 10).take 3 = ["ושמואל", "אמר", "מבעה"]) else
  false

theorem textualCase (m : Bool) :
    (inPassage «rav» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     (words.drop 5).take 5 = ["רב", "אמר", "מבעה", "זה", "אדם"]) ∧
    (mavehMeans true m = m) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

theorem consequence (m : Bool) :
    (inPassage «rav» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     (words.drop 10).take 5 = ["ושמואל", "אמר", "מבעה", "זה", "השן"]) ∧
    (mavehMeans false m = !m) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

end Talmud.MavehIsManOrTooth
