import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.PairedPlacenta
open Catalog
set_option autoImplicit false

def concern (p : Person) (f a : Prop) := (p=«rabbi-elazar-b-pedat» ∧ (¬f ∨ ¬a)) ∨ (p=«rabbi-yochanan-b-napacha» ∧ ¬f)

def attribution9 : List String := ["ור'", "יוחנן", "אמר", "אנו", "אין", "לנו", "אלא", "שליא", "בלא", "ולד", "אבל", "יש", "עמה", "ולד", "בין", "קשורה", "בולד", "בין", "אין", "קשורה", "בולד", "אין", "חוששין", "לולד", "אחר", "והיינו", "דאמר", "ר'", "ירמיה", "לחומרא", "אמרה", "ר'", "אלעזר"]

def participant (p : Person) : Bool :=
  if p = «rabbi-yirmeyah» then decide ((attribution9.drop 26).take 3 = ["דאמר", "ר'", "ירמיה"]) else
  false

theorem dispute (f a : Prop) : (participant «rabbi-yirmeyah» = true) ∧
    ((concern «rabbi-elazar-b-pedat» f a ∧ ¬concern «rabbi-yochanan-b-napacha» f a) ↔ f ∧ ¬a) := by
  refine ⟨by decide, ?_⟩
  have distinct : «rabbi-elazar-b-pedat» ≠ «rabbi-yochanan-b-napacha» := by decide
  unfold concern at *
  grind

theorem attachment (f a : Prop) (h : a → f) (x : ¬concern «rabbi-elazar-b-pedat» f a) : (participant «rabbi-yirmeyah» = true) ∧
    (f ∧ a ∧ ¬concern «rabbi-yochanan-b-napacha» f a) := by
  refine ⟨by decide, ?_⟩
  have distinct : «rabbi-elazar-b-pedat» ≠ «rabbi-yochanan-b-napacha» := by decide
  unfold concern at *
  grind

end Talmud.PairedPlacenta
