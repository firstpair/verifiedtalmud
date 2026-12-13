import VerifiedTalmud.Catalog
import VerifiedTalmud.CupSequence
/-! 63a:26 continues onto 63b:1. Compare Pesachim 119b:6. Model the reported reasoning conditionally. Neither a historical claim nor an inference that absence of a son entails absence of all offspring. The competing explanation on 63b:2 is left open. -/
namespace Talmud.JoshuaEvidence
open Catalog

def genealogy : List String := ["נון", "בנו", "יהושע", "בנו"]
def cupWords : List String := ["נון", "בנו", "יהושע", "בנו"]

def claim (sage : Person) (spoke child : Person → Prop) :=
  sage = «rabbi-levi» ∧ ∀ p, spoke p → ¬child p
theorem wording : genealogy = cupWords ∧ genealogy.length = 4 := by decide
theorem consequence (spoke child son : Person → Prop) (h : claim «rabbi-levi» spoke child)
    (event : spoke «joshua») (sub : ∀ p, son p → child p) :
    ¬son «joshua» ∧ CupSequence.refuses «joshua» :=
  ⟨fun s => h.2 _ event (sub _ s), by unfold CupSequence.refuses; decide⟩
theorem insufficient : ∃ spoke child son : Person → Prop,
    spoke «joshua» ∧ ¬son «joshua» ∧ (∀ p, son p → child p) ∧ ¬claim «rabbi-levi» spoke child :=
  ⟨fun _ => True,fun _ => True,fun _ => False,trivial,id,fun _ x => x.elim,fun h => h.2 «joshua» trivial trivial⟩

end Talmud.JoshuaEvidence
