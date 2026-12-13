import VerifiedTalmud.Catalog

namespace Talmud.NursingSale
open Catalog

/- SOURCE: Bava Batra 78b:7–11.
MODELING: Model two arguments from purposeful speech. The possible independent purpose is inquiry into title for Rava and milk for Rav Pappa. This isolates what is forced by the qualifier, without a general law of contracts. -/

def accounts (p : Person) (title milk included : Prop) :=
  (p = rava ∧ (title ∨ included)) ∨
  (p = «rav-pappa» ∧ (milk ∨ included))
def forced (p : Person) (t m : Prop) := ∀ i, accounts p t m i → i

theorem test (t m : Prop) :
    (forced rava t m ↔ ¬t) ∧ (forced «rav-pappa» t m ↔ ¬m) := by
  have ne : rava ≠ «rav-pappa» := by decide
  simp only [forced,accounts,ne, Ne.symm ne]
  constructor <;> constructor
  · intro h
    have z := h False
    grind
  · grind
  · intro h
    have z := h False
    grind
  · grind

theorem contrast (t m : Prop) :
    (forced rava t m ↔ forced «rav-pappa» t m) ↔ (t ↔ m) := by
  rw [(test t m).1, (test t m).2]
  grind

end Talmud.NursingSale
