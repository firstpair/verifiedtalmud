import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.ArroganceImages
open Catalog
set_option autoImplicit false

def image (p : Person) (h a u : Prop) := (p=«rabbi-hama-b-r-hanina» ∧ (h → a)) ∨ (p=«ulla» ∧ (h → u))

def attribution13 : List String := ["עולא", "אמר", "כאילו", "בנה", "במה", "שנאמר", "(ישעיהו", "ב,", "כב)", "חדלו", "לכם", "מן", "האדם", "אשר", "נשמה", "באפו", "כי", "במה", "נחשב", "הוא", "אל", "תיקרי", "במה", "אלא", "במה"]

def participant (p : Person) : Bool :=
  if p = «isaiah» then decide ((attribution13.drop 6).take 3 = ["(ישעיהו", "ב,", "כב)"]) else
  false

theorem joint (h a u : Prop) (x : image «rabbi-hama-b-r-hanina» h a u) (y : image «ulla» h a u) (k : ¬a ∨ ¬u) : (participant «isaiah» = true) ∧
    (¬h) := by
  refine ⟨by decide, ?_⟩
  have distinct : «rabbi-hama-b-r-hanina» ≠ «ulla» := by decide
  unfold image at *
  grind

theorem independent (a u : Prop) : (participant «isaiah» = true) ∧
    ((image «rabbi-hama-b-r-hanina» True a u ∧ ¬ image «ulla» True a u) ↔ a ∧ ¬u) := by
  refine ⟨by decide, ?_⟩
  have distinct : «rabbi-hama-b-r-hanina» ≠ «ulla» := by decide
  unfold image at *
  grind

end Talmud.ArroganceImages
