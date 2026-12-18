import VerifiedTalmud.Catalog
/-! 22b:20. Assume the stated carrying situation. The aligned explanation requires avoiding contact for teruma. The stricter rule concerns sacrificial food. Shmuel is the source and Rav Yehuda the transmitter. The case begins with sacrificial wine and continues beyond the paragraph. -/
namespace Talmud.CarryingWithAnImpureSeat
open Catalog

def words : List String := ["הנושא", "את", "המדרס", "נושא", "את", "התרומה", "אבל", "לא", "את", "הקודש:", "קודש", "מאי", "טעמא", "לא", "משום", "מעשה", "שהיה", "דאמר", "רב", "יהודה", "אמר", "שמואל", "מעשה", "באחד", "שהיה", "מעביר", "חבית", "של", "יין", "קודש", "ממקום", "למקום"]

abbrev carry1239 (sacred separate : Bool) := !sacred && separate
abbrev report1239 := («shmuel-(amora)»,«rav-yehudah-b-yechezkel»)

def inPassage (p : Person) : Bool :=
  if p = «rav-yehudah-b-yechezkel» then decide ((words.drop 18).take 2 = ["רב", "יהודה"]) else
  if p = «shmuel-(amora)» then decide ((words.drop 21).take 1 = ["שמואל"]) else
  false

theorem textualCase (s : Bool) :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     (words.drop 0).take 10 = ["הנושא", "את", "המדרס", "נושא", "את", "התרומה", "אבל", "לא", "את", "הקודש:"]) ∧
    (carry1239 s true = true ↔ s = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence  :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     (words.drop 17).take 15 = ["דאמר", "רב", "יהודה", "אמר", "שמואל", "מעשה", "באחד", "שהיה", "מעביר", "חבית", "של", "יין", "קודש", "ממקום", "למקום"]) ∧
    (report1239.1 = «shmuel-(amora)» ∧ report1239.2 = «rav-yehudah-b-yechezkel» ∧ carry1239 true true ≠ carry1239 false true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.CarryingWithAnImpureSeat
