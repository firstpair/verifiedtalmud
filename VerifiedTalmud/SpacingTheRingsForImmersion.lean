import VerifiedTalmud.Catalog
/-! 52b:9. The baraita’s rings are already spaced for immersion. Compare Rabbi Ami’s account in which they were widened. Test only access of the water at the join. If a ring was already loose the access test succeeds with either history. For a tight ring the model requires an effective alteration. -/
namespace Talmud.SpacingTheRingsForImmersion
open Catalog

def words : List String := ["במתניתא", "תני", "במחוללין"]

def context52bp5 : List String := ["א\"ר", "אמי", "בשריתכן"]
def context52bp4 : List String := ["וטובלן", "במקומן:", "והאיכא", "חציצה"]
def accessible (gap enlarged : Bool) := gap || enlarged
def inPassage (p : Person) : Bool :=
  if p = «rabbi-ammi» then decide ((context52bp5.drop 0).take 2 = ["א\"ר", "אמי"]) else
  false

theorem textualCase (gap : Bool) :
    (inPassage «rabbi-ammi» = true ∧
     (words.drop 0).take 3 = ["במתניתא", "תני", "במחוללין"]) ∧
    (((context52bp4.drop 0).take 4 = ["וטובלן", "במקומן:", "והאיכא", "חציצה"] ∧ (context52bp5.drop 2).take 1 = ["בשריתכן"]) ∧ (accessible gap true = accessible gap false ↔ gap = true)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases gap <;> decide

theorem consequence (gap widened : Bool) :
    (inPassage «rabbi-ammi» = true ∧
     (words.drop 1).take 2 = ["תני", "במחוללין"]) ∧
    (((context52bp4.drop 0).take 4 = ["וטובלן", "במקומן:", "והאיכא", "חציצה"] ∧ (context52bp5.drop 2).take 1 = ["בשריתכן"]) ∧ ((accessible gap widened = true ∧ widened = false) ↔ gap = true ∧ widened = false)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases gap <;> cases widened <;> decide

end Talmud.SpacingTheRingsForImmersion
