import VerifiedTalmud.Catalog
/-! 23a:1. Separate the coordinated name from its two-word predicate. Compare the consonants after the introductory letters in each form. -/
namespace Talmud.RavasInclinationInMegillah
open Catalog

def words : List String := ["ורבא", "דמצלי", "אצלויי:"]

abbrev gesture := words.tail

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 0).take 1 = ["ורבא"]) else
  false

theorem textualCase  :
    (inPassage «rava» = true ∧
     (words.drop 0).take 3 = ["ורבא", "דמצלי", "אצלויי:"]) ∧
    (words.head? = some "ורבא" ∧ gesture = ["דמצלי", "אצלויי:"]) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rava» = true ∧
     (words.drop 1).take 2 = ["דמצלי", "אצלויי:"]) ∧
    ((gesture[0]!.toList.drop 2).take 2 = ["צ".toList.head!, "ל".toList.head!] ∧ (gesture[0]!.toList.drop 2).take 2 = (gesture[1]!.toList.drop 1).take 2) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.RavasInclinationInMegillah
