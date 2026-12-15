import VerifiedTalmud.Catalog
/-! 54b:7. Separate the interrogative from the simile the passage asks to explain. The verb introduces a demonstration. Its mechanics are outside the cited words. -/
namespace Talmud.YehudasDemonstrationOfTheSimile
open Catalog

def words : List String := ["נטל", "את", "הדם", "ממי", "שממרס", "בו", "וכו'", "מאי", "כמצליף", "מחוי", "רב", "יהודה"]

abbrev question := (words.drop 7).take 2
abbrev response := words.drop 9

def inPassage (p : Person) : Bool :=
  if p = «rav-yehudah-b-yechezkel» then decide ((words.drop 10).take 2 = ["רב", "יהודה"]) else
  false

theorem textualCase  :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     (words.drop 7).take 2 = ["מאי", "כמצליף"]) ∧
    (question = ["מאי","כמצליף"]) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     (words.drop 9).take 3 = ["מחוי", "רב", "יהודה"]) ∧
    (response.head? = some "מחוי" ∧ response.tail = ["רב","יהודה"]) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.YehudasDemonstrationOfTheSimile
