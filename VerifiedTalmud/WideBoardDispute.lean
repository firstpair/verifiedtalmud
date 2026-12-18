import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.WideBoardDispute
open Catalog
set_option autoImplicit false

def dispute (p : Person) (w : Nat) (d : Prop) := p=«rav» ∧ (d ↔ 4≤w) ∨ p=«shmuel-(amora)» ∧ (d ↔ w<4)

def attribution11 : List String := ["הניחא", "לרב", "דאמר", "מחלוקת", "בשיש", "בהן", "ארבעה", "דר'", "מאיר", "אית", "ליה", "גזרת", "תקרה", "ורבי", "יהודה", "לית", "ליה", "גזרת", "תקרה", "אלא", "לשמואל", "דאמר", "בשאין", "בהן", "ארבעה", "מחלוקת", "אבל", "יש", "בהן", "ארבעה", "דברי", "הכל", "פסולה", "סיפא", "במאי", "פליגי"]

def participant (p : Person) : Bool :=
  if p = «rabbi-meir» then decide ((attribution11.drop 7).take 2 = ["דר'", "מאיר"]) else
  if p = «rabbi-yehudah-b-ilai» then decide ((attribution11.drop 13).take 2 = ["ורבי", "יהודה"]) else
  false

theorem inverse (w : Nat) (d : Prop) (x : dispute «rav» w d) : (participant «rabbi-meir» = true ∧
     participant «rabbi-yehudah-b-ilai» = true) ∧
    (¬dispute «shmuel-(amora)» w d ∧ (dispute «shmuel-(amora)» w (¬d))) := by
  refine ⟨by decide, ?_⟩
  have distinct : «rav» ≠ «shmuel-(amora)» := by decide
  unfold dispute at *
  grind

theorem crossing (w k : Nat) (x : dispute «shmuel-(amora)» w True) : (participant «rabbi-meir» = true ∧
     participant «rabbi-yehudah-b-ilai» = true) ∧
    ((dispute «rav» (w+k) True ↔ 4-w≤k) ∧ dispute «rav» w False) := by
  refine ⟨by decide, ?_⟩
  have distinct : «rav» ≠ «shmuel-(amora)» := by decide
  unfold dispute at *
  grind

end Talmud.WideBoardDispute
