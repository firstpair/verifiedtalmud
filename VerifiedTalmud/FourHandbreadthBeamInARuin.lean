import VerifiedTalmud.Catalog
/-! 86a:16. The input is the width of the cross beam in handbreadths; four suffice. Any width of four or more meets the measure. Rav Naḥman’s report from Rabba bar Avuh follows in the next paragraph. -/
namespace Talmud.FourHandbreadthBeamInARuin
open Catalog

def words : List String := ["ואלא", "הא", "דאמר", "רב", "יהודה", "קורה", "ארבע", "מתרת", "בחורבה", "ורב", "נחמן", "אמר", "רבה", "בר", "אבוה"]

abbrev beamPermits (widthHandbreadths : Nat) : Bool := decide (widthHandbreadths ≥ 4)

def inPassage (p : Person) : Bool :=
  if p = «rav-yehudah-b-yechezkel» then decide ((words.drop 3).take 2 = ["רב", "יהודה"]) else
  if p = «rav-nachman-b-yaakov» then decide ((words.drop 9).take 2 = ["ורב", "נחמן"]) else
  if p = «rabbah-b-avuha» then decide ((words.drop 12).take 3 = ["רבה", "בר", "אבוה"]) else
  false

theorem textualCase  :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «rav-nachman-b-yaakov» = true ∧
     inPassage «rabbah-b-avuha» = true ∧
     (words.drop 5).take 4 = ["קורה", "ארבע", "מתרת", "בחורבה"]) ∧
    (beamPermits 4 = true ∧ beamPermits 3 = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «rav-nachman-b-yaakov» = true ∧
     inPassage «rabbah-b-avuha» = true ∧
     (words.drop 9).take 6 = ["ורב", "נחמן", "אמר", "רבה", "בר", "אבוה"]) ∧
    (beamPermits 5 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.FourHandbreadthBeamInARuin
