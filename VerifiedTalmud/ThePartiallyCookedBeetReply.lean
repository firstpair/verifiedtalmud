import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.RawBeetsQuestion
/-! 29a:1. The reply to the objection at 28b:24 assigns Rav Ḥisda’s warning to partial cooking. In Rav Hamnuna’s first version the eligible raw case and the warned-about case are distinct. This formalizes the textual distinction only. Apply the objection theorem from the preceding folio to a single state. The alternate report in 29a:2 is separate. -/
namespace Talmud.ThePartiallyCookedBeetReply
open Catalog

def words : List String := ["ההוא", "בבשיל", "ולא", "בשיל"]

abbrev objection1646 := Talmud.RawBeetsQuestion.objection «rav-chisda»
abbrev premises1646 := Talmud.RawBeetsQuestion.premises
def inPassage (p : Person) : Bool := [«rav-hamnuna-unspecified-bavli»,«rav-chisda»].contains p

theorem textualCase  :
    (inPassage «rav-hamnuna-unspecified-bavli» = true ∧
     inPassage «rav-chisda» = true ∧
     (words.drop 0).take 4 = ["ההוא", "בבשיל", "ולא", "בשיל"]) ∧
    (premises1646 False True True ∧ ¬ objection1646 False ∧ objection1646 True) := by
  refine ⟨by decide, ?_⟩
  simp [objection1646,premises1646,Talmud.RawBeetsQuestion.objection,Talmud.RawBeetsQuestion.premises]

theorem consequence (h f e : Prop) :
    (inPassage «rav-hamnuna-unspecified-bavli» = true ∧
     inPassage «rav-chisda» = true ∧
     (words.drop 1).take 3 = ["בבשיל", "ולא", "בשיל"]) ∧
    (objection1646 h → premises1646 h f e → ¬e) := by
  refine ⟨by decide, ?_⟩
  exact Talmud.RawBeetsQuestion.tension h f e

end Talmud.ThePartiallyCookedBeetReply
