import VerifiedTalmud.Catalog
/-! 28b:28. Their introduction continues on 29a. Mar Ukva accepts the end of the relationship after their sister’s death but does not expect compliance. Only the two reasons discussed are tested. Anticipated disregard of the verdict is independently sufficient for his refusal, whatever the answer about kinship. -/
namespace Talmud.MarUkvaAndHisFormerInLaws
open Catalog

def words : List String := ["בני", "חמוה", "דמר", "עוקבא"]

abbrev declines809 (kin obey : Bool) := kin || !obey

def inPassage (p : Person) : Bool :=
  if p = «mar-ukva» then decide ((words.drop 2).take 2 = ["דמר", "עוקבא"]) else
  false

theorem textualCase (o : Bool) :
    (inPassage «mar-ukva» = true ∧
     (words.drop 0).take 4 = ["בני", "חמוה", "דמר", "עוקבא"]) ∧
    (declines809 false o = true ↔ o = false) := by
  refine ⟨by decide, ?_⟩
  cases o <;> decide

theorem consequence (k : Bool) :
    (inPassage «mar-ukva» = true ∧
     (words.drop 0).take 4 = ["בני", "חמוה", "דמר", "עוקבא"]) ∧
    (declines809 k false = true ∧ declines809 true false = declines809 false false) := by
  refine ⟨by decide, ?_⟩
  cases k <;> decide

end Talmud.MarUkvaAndHisFormerInLaws
