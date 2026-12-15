import VerifiedTalmud.Catalog
/-! 13b:1–2. The discussion continuing from 13a concerns an inference about the sons from alleged indifference to the wife’s conduct. The first tanna denies that premise. This tests dependence on the disputed premise within the reported argument alone. -/
namespace Talmud.TheFirstTannasReservationAboutTheSons
open Catalog

def paragraph1 : List String := ["בניו", "ממזרין"]
def paragraph2 : List String := ["ות\"ק", "אשתו", "לא", "מפקר"]

def words : List String := paragraph1 ++ paragraph2
abbrev inference79 (indifferent acceptsInference : Bool) := indifferent && acceptsInference

theorem textualCase (a : Bool) :
    ((words.drop 0).take 2 = ["בניו", "ממזרין"] ∧
     (words.drop 2).take 4 = ["ות\"ק", "אשתו", "לא", "מפקר"]) ∧
    (inference79 false a = false) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

theorem consequence (a : Bool) :
    ((words.drop 0).take 2 = ["בניו", "ממזרין"] ∧
     (words.drop 3).take 3 = ["אשתו", "לא", "מפקר"]) ∧
    (inference79 true a ≠ inference79 false a ↔ a = true) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

end Talmud.TheFirstTannasReservationAboutTheSons
