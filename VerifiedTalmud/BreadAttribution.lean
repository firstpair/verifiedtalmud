import VerifiedTalmud.Catalog
/-! 27a:9. Retain both versions of the baraita. Distinguish Rabbi from the Sages and Shmuel’s version from the objection. -/
namespace Talmud.BreadAttribution
open Catalog

def words : List String := ["רבי", "אומר", "הפת", "מותרת", "וחכמים", "אומרים", "הפת", "אסורה", "והתניא", "איפכא", "שמואל", "איפכא", "תני"]

def permit (source : Option Person) (view : Option Person) :=
  if source = some «shmuel-(amora)» then view = some «rabi» else view = none
theorem reversal (v : Option Person) (h : v = some «rabi» ∨ v = none) :
    permit (some «shmuel-(amora)») v ↔ ¬ permit none v := by
  rcases h with rfl|rfl <;> simp [permit]
theorem assignments :
    words[3]? = some "מותרת" ∧ words[7]? = some "אסורה" ∧
    permit (some «shmuel-(amora)») (some «rabi») ∧ ¬ permit (some «shmuel-(amora)») none := by
  simp [permit,words]

end Talmud.BreadAttribution
