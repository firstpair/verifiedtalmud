import VerifiedTalmud.Catalog
/-! 104a:15. Consider a detached hide after sprinkling. The objection compares ordinary validity with a preexisting hidden defect, assuming such a defect defeats acceptance. Apply the reported acceptance of the hide when a defect comes to light only later. The exception changes this test only where blood was actually sprinkled. It concerns the hide alone. -/
namespace Talmud.AnUndetectedIntestinalWound
open Catalog

def words : List String := ["והאיכא", "נמצאת", "טריפה", "בבני", "מעיים"]
def context104ap10 : List String := ["א\"ר", "חנינא", "סגן", "הכהנים", "כו':", "ולא", "הרי", "פרים", "הנשרפים", "ושעירים", "הנשרפים"]
def context104ap16 : List String := ["קסבר", "נמצאת", "טריפה", "בבני", "מעיים", "מרצה", "דיקא", "נמי", "דקתני", "א\"ר", "עקיבא", "מדבריו", "למדנו", "שהמפשיט", "את", "הבכור", "ונמצא", "טריפה", "שיאותו", "הכהנים", "בעורו", "ש\"מ"]


def hideAccepted (hidden counts sprayed : Bool) := sprayed && (!hidden || counts)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-hanina-segan-hakohanim» then decide ((context104ap10.drop 1).take 3 = ["חנינא", "סגן", "הכהנים"]) else
  if p = «rabbi-akiva» then decide ((context104ap16.drop 9).take 2 = ["א\"ר", "עקיבא"]) else
  false

theorem pressureOnTestimony (h : Bool) :
    (inPassage «rabbi-hanina-segan-hakohanim» = true ∧
     (words.drop 0).take 5 = ["והאיכא", "נמצאת", "טריפה", "בבני", "מעיים"]) ∧
    (hideAccepted h false true ≠ hideAccepted false false true ↔ h = true) := by
  refine ⟨by decide, ?_⟩
  cases h <;> decide

theorem firstbornComparison (h s : Bool) :
    (inPassage «rabbi-hanina-segan-hakohanim» = true ∧
     inPassage «rabbi-akiva» = true ∧
     (context104ap16.drop 1).take 5 = ["נמצאת", "טריפה", "בבני", "מעיים", "מרצה"] ∧
     (words.drop 1).take 4 = ["נמצאת", "טריפה", "בבני", "מעיים"]) ∧
    (hideAccepted h true s ≠ hideAccepted h false s ↔ h = true ∧ s = true) := by
  refine ⟨by decide, ?_⟩
  cases h <;> cases s <;> decide

end Talmud.AnUndetectedIntestinalWound
