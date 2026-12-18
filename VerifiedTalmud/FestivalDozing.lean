import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.FestivalDozing
open Catalog
set_option autoImplicit false

def possible (p : Person) (d : Nat) (s n : Prop) := p=«rabbi-yochanan-b-napacha» ∧ (3≤d → s ∨ n)

def attribution10 : List String := ["תניא", "אמר", "ר'", "יהושע", "בן", "חנניה", "כשהיינו", "שמחים", "שמחת", "בית", "השואבה", "לא", "ראינו", "שינה", "בעינינו", "כיצד", "שעה", "ראשונה", "תמיד", "של", "שחר", "משם", "לתפלה", "משם", "לקרבן", "מוסף", "משם", "לתפלת", "המוספין", "משם", "לבית", "המדרש", "משם", "לאכילה", "ושתיה", "משם", "לתפלת", "המנחה", "משם", "לתמיד", "של", "בין", "הערבים", "מכאן", "ואילך", "לשמחת", "בית", "השואבה"]

def participant (p : Person) : Bool :=
  if p = «rabbi-yehoshua-b-hananyah» then decide ((attribution10.drop 3).take 3 = ["יהושע", "בן", "חנניה"]) else
  false

theorem dozing (d : Nat) (x : 3≤d) : (participant «rabbi-yehoshua-b-hananyah» = true) ∧
    ((possible «rabbi-yochanan-b-napacha» d False False → False) ∧ possible «rabbi-yochanan-b-napacha» d False True) := by
  refine ⟨by decide, ?_⟩
  unfold possible at *
  grind

theorem limit (d : Nat) : (participant «rabbi-yehoshua-b-hananyah» = true) ∧
    ((¬possible «rabbi-yochanan-b-napacha» d False False ∧ possible «rabbi-yochanan-b-napacha» d False True) ↔ 3≤d) := by
  refine ⟨by decide, ?_⟩
  unfold possible at *
  grind

end Talmud.FestivalDozing
