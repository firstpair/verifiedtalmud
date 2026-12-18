import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

/-!
SOURCE: Berakhot 29a:23-27. Rabbi Tanhum’s reported permission to continue is reconciled with repetition by earlier recollection.
MODEL: Test repair of the omitted request before the later blessing in individual prayer, contrasting the proposed congregational explanation.
-/
namespace Talmud.RainRequestOpportunity
open Catalog

def test (v : Person) (r s : Nat) := v=«rabbi-tanchum» ∧ (r<s)

def attribution23 : List String := ["גופא", "א\"ר", "תנחום", "אמר", "רב", "אסי", "טעה", "ולא", "הזכיר", "גבורות", "גשמים", "בתחיית", "המתים", "מחזירין", "אותו", "שאלה", "בברכת", "השנים", "אין", "מחזירין", "אותו", "מפני", "שיכול", "לאומרה", "בשומע", "תפלה", "והבדלה", "בחונן", "הדעת", "אין", "מחזירין", "אותו", "מפני", "שיכול", "לאומרה", "על", "הכוס"]

def participant (p : Person) : Bool :=
  if p = «rav-assi» then decide ((attribution23.drop 4).take 2 = ["רב", "אסי"]) else
  false

theorem criterion (r s k : Nat) (h : test «rabbi-tanchum» r s) :
    (participant «rav-assi» = true) ∧
    (test «rabbi-tanchum» (r+k) s ↔ k<s-r) := by
  refine ⟨by decide, ?_⟩
  simp [test] at * <;> grind

theorem boundary (r s : Nat) (c : Prop) :
    (participant «rav-assi» = true) ∧
    ((test «rabbi-tanchum» r s ↔ c) ∧ (test «rabbi-tanchum» s s ↔ c) → s≤r) := by
  refine ⟨by decide, ?_⟩
  simp [test] at * <;> grind

end Talmud.RainRequestOpportunity
