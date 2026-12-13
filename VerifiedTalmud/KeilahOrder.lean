import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Yoma 7:3:8. The same consultation by David is cited for answers to the first and the second question. Bracketed text reverses the order to place Saul's descent before the conditional question.
MODEL: two distinct questions. Compare the first in dependency order and the second in spoken order.
-/
namespace Talmud.KeilahOrder
open Catalog

inductive Query where
  | descent (king : Person)
  | surrender (subject : Person)
  deriving DecidableEq

def written (speaker king : Person) := (Query.surrender speaker, Query.descent king)
def ordered (speaker king : Person) := (Query.descent king, Query.surrender speaker)
def response {α : Type} (first : Bool) (pair : α × α) :=
  if first then pair.1 else pair.2

theorem observationalEquivalence (first second : Bool) :
    response first (written «king-david» «king-saul») =
      response second (ordered «king-david» «king-saul») ↔ first ≠ second := by
  cases first <;> cases second <;> simp [written,ordered,response]

theorem noOrderBlindRule :
    ¬∃ first, ∀ q, (q = written «king-david» «king-saul» ∨
      q = ordered «king-david» «king-saul») → response first q = .descent «king-saul» := by
  rintro ⟨f,h⟩
  have a := h _ (Or.inl rfl)
  have b := h _ (Or.inr rfl)
  cases f <;> simp [written,ordered,response] at a b

theorem excess (answered : Query → Prop)
    (only : ∀ q, answered q → q = .descent «king-saul» ∨ q = .surrender «king-david»)
    (a b c : Query) (ha : answered a) (hb : answered b) (hc : answered c) :
    a=b ∨ a=c ∨ b=c := by
  grind

end Talmud.KeilahOrder
