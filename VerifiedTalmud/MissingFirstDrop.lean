import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.MissingFirstDrop
open Catalog
set_option autoImplicit false

def observed (p : Person) (f l r : Prop) := p=«rav-yehudah-b-yechezkel» ∧ (r ↔ f ∨ l)

def attribution9 : List String := ["אמר", "רב", "יהודה", "מרישא", "הוה", "חזינא", "דמא", "כיון", "דאמרה", "לי", "אמיה", "דיצחק", "ברי", "האי", "טיפתא", "קמייתא", "לא", "מייתינן", "לה", "קמייהו", "דרבנן", "משום", "דזהימא", "לא", "חזינא"]

def participant (p : Person) : Bool :=
  if p = «rav-yitzhak-b-rav-yehudah» then decide ((attribution9.drop 11).take 2 = ["דיצחק", "ברי"]) else
  false

theorem underdetermined (l r : Prop) : (participant «rav-yitzhak-b-rav-yehudah» = true) ∧
    ((observed «rav-yehudah-b-yechezkel» True l r ∧ observed «rav-yehudah-b-yechezkel» False l r) ↔ l ∧ r) := by
  refine ⟨by decide, ?_⟩
  unfold observed at *
  grind

theorem separation (f l : Prop) (h : ¬l) : (participant «rav-yitzhak-b-rav-yehudah» = true) ∧
    ((observed «rav-yehudah-b-yechezkel» f l True ↔ f) ∧ (observed «rav-yehudah-b-yechezkel» f l False ↔ ¬f)) := by
  refine ⟨by decide, ?_⟩
  unfold observed at *
  grind

end Talmud.MissingFirstDrop
