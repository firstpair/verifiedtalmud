import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.ThreadIntention
open Catalog
set_option autoImplicit false

def accepts (p : Person) (w : Prop) := p=«rav» ∧ w

def attribution7 : List String := ["אמר", "רב", "יהודה", "אמר", "רב", "עשאן", "מן", "הקוצים", "ומן", "הנימין", "ומן", "הגרדין", "פסולה", "מן", "הסיסין", "כשירה"]

def participant (p : Person) : Bool :=
  if p = «rav-yehudah-b-yechezkel» then decide ((attribution7.drop 1).take 2 = ["רב", "יהודה"]) else
  false

theorem split (w : Prop) : (participant «rav-yehudah-b-yechezkel» = true) ∧
    (accepts «rav» w ∧ ¬accepts «shmuel-(amora)» w ↔ w) := by
  refine ⟨by decide, ?_⟩
  have h : «rav» ≠ «shmuel-(amora)» := by decide
  unfold accepts
  grind

theorem limit (w : Prop) (h : ¬accepts «rav» w) : (participant «rav-yehudah-b-yechezkel» = true) ∧
    (¬accepts «shmuel-(amora)» w ∧ ¬w) := by
  refine ⟨by decide, ?_⟩
  have a : «rav» ≠ «shmuel-(amora)» := by decide
  unfold accepts at *
  grind

end Talmud.ThreadIntention
