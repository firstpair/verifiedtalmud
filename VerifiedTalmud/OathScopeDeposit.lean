import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

/-!
SOURCE: Bava Kamma 106a:4-5. Rava separates the loan rationale from the deposit case but acknowledges Rav’s broader ruling.
MODEL: Model exemption after an accepted denial oath and subsequent witnesses. Rava’s narrower predicate denotes what seems reasonable to him, not a competing report of Rav’s words.
-/
namespace Talmud.OathScopeDeposit
open Catalog

def test (v : Person) (o d : Prop) := o ∧ (v=«rav» ∨ v=«rava» ∧ ¬d)

def attribution4 : List String := ["גופא", "אמר", "רב", "הונא", "אמר", "רב", "מנה", "לי", "בידך", "והלה", "אומר", "אין", "לך", "בידי", "כלום", "ונשבע", "ובאו", "עדים", "פטור", "שנאמר", "ולקח", "בעליו", "ולא", "ישלם", "כיון", "שקבלו", "בעלים", "שבועה", "שוב", "אין", "משלמין", "ממון"]

def participant (p : Person) : Bool :=
  if p = «rav-huna» then decide ((attribution4.drop 2).take 2 = ["רב", "הונא"]) else
  false

theorem criterion (o d : Prop) :
    (participant «rav-huna» = true) ∧
    (test «rav» o d ∧ ¬test «rava» o d ↔ o ∧ d) := by
  refine ⟨by decide, ?_⟩
  simp [test,«rav»,«rava»] at * <;> grind

theorem boundary (o d : Prop) :
    (participant «rav-huna» = true) ∧
    ((test «rava» o d ∨ test «rava» o (¬d)) ∧ ¬(test «rava» o d ∧ test «rava» o (¬d)) ↔ test «rav» o d) := by
  refine ⟨by decide, ?_⟩
  simp [test,«rav»,«rava»] at * <;> grind

end Talmud.OathScopeDeposit
