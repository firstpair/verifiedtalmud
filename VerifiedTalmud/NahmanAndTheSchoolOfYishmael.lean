import VerifiedTalmud.Catalog
/-! 39b:13. The clause names Nahman as the holder of a view and Yishmael as the namesake of the school. The aligned account supplies the issue of silk garments. The two words of the school formula immediately precede the name. Avoid attributing the teaching directly to the school’s namesake. -/
namespace Talmud.NahmanAndTheSchoolOfYishmael
open Catalog

def words : List String := ["ורב", "נחמן", "כדתנא", "דבי", "רבי", "ישמעאל"]

abbrev comparison := («rav-nachman-b-yaakov»,«rabbi-yishmael-b-elisha»)

def inPassage (p : Person) : Bool :=
  if p = «rav-nachman-b-yaakov» then decide ((words.drop 0).take 2 = ["ורב", "נחמן"]) else
  if p = «rabbi-yishmael-b-elisha» then decide ((words.drop 4).take 2 = ["רבי", "ישמעאל"]) else
  false

theorem textualCase  :
    (inPassage «rav-nachman-b-yaakov» = true ∧
     inPassage «rabbi-yishmael-b-elisha» = true ∧
     (words.drop 0).take 6 = ["ורב", "נחמן", "כדתנא", "דבי", "רבי", "ישמעאל"]) ∧
    (comparison.1 = «rav-nachman-b-yaakov» ∧ comparison.2 = «rabbi-yishmael-b-elisha») := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rav-nachman-b-yaakov» = true ∧
     inPassage «rabbi-yishmael-b-elisha» = true ∧
     (words.drop 2).take 4 = ["כדתנא", "דבי", "רבי", "ישמעאל"]) ∧
    (words.drop 2 = ["כדתנא","דבי","רבי","ישמעאל"]) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.NahmanAndTheSchoolOfYishmael
