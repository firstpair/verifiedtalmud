import VerifiedTalmud.Catalog
/-! 32a:8. The first flag says he shapes a lamp, the second that it is a Festival. Doing so creates a vessel, which is forbidden. The first flag selects Rabbi Yehuda’s view, the second says the wick is cut by fire. The first Tanna forbids cutting it; Rabbi Yehuda permits cutting it in a flame. -/
namespace Talmud.CuttingTheWickInFire
open Catalog

def words : List String := ["מתני׳", "אין", "פוחתין", "את", "הנר", "מפני", "שהוא", "עושה", "כלי", "ואין", "עושין", "פחמין", "ביום", "טוב", "ואין", "חותכין", "את", "הפתילה", "ר'", "יהודה", "אומר", "חותכה", "באור:"]

abbrev formsVessel (shapesLamp onFestival : Bool) := shapesLamp && onFestival
abbrev wickMayBeCut (yehudahView byFire : Bool) := yehudahView && byFire

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 18).take 4 = ["ר'", "יהודה", "אומר", "חותכה"]) else
  false

theorem textualCase (s f : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 1).take 8 = ["אין", "פוחתין", "את", "הנר", "מפני", "שהוא", "עושה", "כלי"]) ∧
    (formsVessel s f = true ↔ s = true ∧ f = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> cases f <;> decide

theorem consequence (y f : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 18).take 4 = ["ר'", "יהודה", "אומר", "חותכה"]) ∧
    (wickMayBeCut y f = true ↔ y = true ∧ f = true) := by
  refine ⟨by decide, ?_⟩
  cases y <;> cases f <;> decide

end Talmud.CuttingTheWickInFire
