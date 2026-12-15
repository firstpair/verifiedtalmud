import VerifiedTalmud.Catalog
/-! 67a:18. Rav Yehuda transmits the gloss in Rav’s name. The ordered pair distinguishes reporter and source. This classification tests the scope of the gloss, assigning the term here to the city case. -/
namespace Talmud.TheCityInRavsGloss
open Catalog

def words : List String := ["גמ׳", "אמר", "רב", "יהודה", "אמר", "רב", "מדיחי", "עיר", "הנדחת", "שנו", "כאן:"]

abbrev report := («rav-yehudah-b-yechezkel», «rav»)
abbrev cityCase (subverts city : Bool) := subverts && city

def inPassage (p : Person) : Bool :=
  if p = «rav-yehudah-b-yechezkel» then decide ((words.drop 2).take 2 = ["רב", "יהודה"]) else
  if p = «rav» then decide ((words.drop 4).take 3 = ["אמר", "רב", "מדיחי"]) else
  false

theorem textualCase  :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «rav» = true ∧
     (words.drop 1).take 5 = ["אמר", "רב", "יהודה", "אמר", "רב"]) ∧
    (report.1 = «rav-yehudah-b-yechezkel» ∧ report.2 = «rav» ∧ report.1 ≠ report.2) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (b : Bool) :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «rav» = true ∧
     (words.drop 6).take 5 = ["מדיחי", "עיר", "הנדחת", "שנו", "כאן:"]) ∧
    (cityCase b true = b ∧ cityCase b false = false) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

end Talmud.TheCityInRavsGloss
