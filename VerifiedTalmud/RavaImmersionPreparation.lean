import VerifiedTalmud.Catalog
/-! 66a:26. Rava’s instruction continues on 66b:1. In the account of preparing for immersion, natron can pull out hair. The second reason in the continuation concerns sand adhering to the hair. -/
namespace Talmud.RavaImmersionPreparation
open Catalog

def words : List String := ["אמר", "רבא", "אשה"]

def context66bp1 : List String := ["לא", "תחוף", "לא", "בנתר", "ולא", "בחול", "בנתר", "משום", "דמקטף", "ובחול", "משום", "דמסריך"]
inductive Material where
  | natron | sand
  deriving DecidableEq
inductive Problem where
  | pullsHair | adheres
  deriving DecidableEq
def objection : Material → Problem
  | .natron => .pullsHair
  | .sand => .adheres

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 0).take 2 = ["אמר", "רבא"]) else
  false

theorem textualCase  :
    (inPassage «rava» = true ∧
     (words.drop 0).take 3 = ["אמר", "רבא", "אשה"]) ∧
    ((context66bp1.drop 0).take 12 = ["לא", "תחוף", "לא", "בנתר", "ולא", "בחול", "בנתר", "משום", "דמקטף", "ובחול", "משום", "דמסריך"] ∧ (objection .natron = .pullsHair)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (m : Material) :
    (inPassage «rava» = true ∧
     (words.drop 0).take 3 = ["אמר", "רבא", "אשה"]) ∧
    ((context66bp1.drop 0).take 12 = ["לא", "תחוף", "לא", "בנתר", "ולא", "בחול", "בנתר", "משום", "דמקטף", "ובחול", "משום", "דמסריך"] ∧ (objection m = .adheres ↔ m = .sand)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases m <;> decide

end Talmud.RavaImmersionPreparation
