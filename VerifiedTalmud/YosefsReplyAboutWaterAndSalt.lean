import VerifiedTalmud.Catalog
/-! 27a:15. The introductory formula precedes the discussion of adding oil on Eruvin 27b. Use 27b:1–2 as context. Model the additional cost covered by the oil purchase, leaving the status of oil itself separate. -/
namespace Talmud.YosefsReplyAboutWaterAndSalt
open Catalog

def words : List String := ["אמר", "רב", "יוסף"]

abbrev speaker := «rav-yosef-b-chiyya»
abbrev covered (oil bundled : Bool) := oil && bundled

def inPassage (p : Person) : Bool :=
  if p = «rav-yosef-b-chiyya» then decide ((words.drop 1).take 2 = ["רב", "יוסף"]) else
  false

theorem textualCase  :
    (inPassage «rav-yosef-b-chiyya» = true ∧
     (words.drop 0).take 3 = ["אמר", "רב", "יוסף"]) ∧
    (speaker = «rav-yosef-b-chiyya» ∧ words.length = 3) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (o : Bool) :
    (inPassage «rav-yosef-b-chiyya» = true ∧
     (words.drop 0).take 3 = ["אמר", "רב", "יוסף"]) ∧
    (covered o true ≠ covered o false ↔ o = true) := by
  refine ⟨by decide, ?_⟩
  cases o <;> decide

end Talmud.YosefsReplyAboutWaterAndSalt
