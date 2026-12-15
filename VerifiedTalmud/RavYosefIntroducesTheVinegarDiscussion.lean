import VerifiedTalmud.Catalog
/-! 31b:12. Divide the speech formula from the title and personal name. The three words introduce the next page. Do not import its qualifications here. -/
namespace Talmud.RavYosefIntroducesTheVinegarDiscussion
open Catalog

def words : List String := ["אמר", "רב", "יוסף"]

abbrev formula := words.take 1
abbrev speaker := (words.drop 1).take 2
abbrev assertion := words.drop 3

def inPassage (p : Person) : Bool :=
  if p = «rav-yosef-b-chiyya» then decide ((words.drop 1).take 2 = ["רב", "יוסף"]) else
  false

theorem textualCase  :
    (inPassage «rav-yosef-b-chiyya» = true ∧
     (words.drop 0).take 3 = ["אמר", "רב", "יוסף"]) ∧
    (formula = ["אמר"] ∧ speaker = ["רב","יוסף"]) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rav-yosef-b-chiyya» = true ∧
     (words.drop 1).take 2 = ["רב", "יוסף"]) ∧
    (formula ++ speaker = words ∧ assertion = []) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.RavYosefIntroducesTheVinegarDiscussion
