import VerifiedTalmud.Catalog
import VerifiedTalmud.DenyingTheWitnessedAdmission
/-! 29a:37. Take the hidden-witness setting from the aligned edition. Formalize “only” as a necessary condition, allowing any further requirements. Check the continuation against Sanhedrin 29b, paragraph 1. Only denying that the witnessed words were spoken contradicts that testimony. -/
namespace Talmud.AbayesQualificationAboutTeasing
open Catalog

def words : List String := ["אמר", "אביי", "לא", "שנו", "אלא", "דאמר", "משטה", "אני", "בך", "אבל", "אמר"]

abbrev exemption1233 (teasing : Prop) (otherGrounds : Prop) := teasing ∧ otherGrounds

def inPassage (p : Person) : Bool :=
  if p = «abaye» then decide ((words.drop 1).take 1 = ["אביי"]) else
  false

theorem textualCase (t g : Prop) :
    (inPassage «abaye» = true ∧
     (words.drop 2).take 7 = ["לא", "שנו", "אלא", "דאמר", "משטה", "אני", "בך"]) ∧
    (exemption1233 t g → t) := by
  refine ⟨by decide, ?_⟩
  exact And.left

theorem consequence  :
    (inPassage «abaye» = true ∧
     (words.drop 6).take 5 = ["משטה", "אני", "בך", "אבל", "אמר"]) ∧
    (Talmud.DenyingTheWitnessedAdmission.words.take 4 = ["לא","היו","דברים","מעולם"] ∧ Talmud.DenyingTheWitnessedAdmission.falseDenial221 true false = false ∧ Talmud.DenyingTheWitnessedAdmission.falseDenial221 true true = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.AbayesQualificationAboutTeasing
