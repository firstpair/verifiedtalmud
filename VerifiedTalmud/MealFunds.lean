import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.MealFunds
open Catalog
set_option autoImplicit false

def combined (p : Person) (f m w : Prop) := p=«rav-huna» ∧ (f ∧ m ∧ w)

def attribution8 : List String := ["רבי", "יוסי", "בר'", "יהודה", "אומר", "עד", "שיגנוב", "משל", "אביו", "ומשל", "אמו:", "אמו", "מנא", "לה", "מה", "שקנתה", "אשה", "קנה", "בעלה", "אמר", "רבי", "יוסי", "בר'", "חנינא", "מסעודה", "המוכנת", "לאביו", "ולאמו"]
def attribution9 : List String := ["והאמר", "רבי", "חנן", "בר", "מולדה", "אמר", "רב", "הונא", "אינו", "חייב", "עד", "שיקנה", "בשר", "בזול", "ויאכל", "יין", "בזול", "וישתה", "אלא", "אימא", "מדמי", "סעודה", "המוכנת", "לאביו", "ולאמו"]

def participant (p : Person) : Bool :=
  if p = «rabbi-yose-b-yehudah» then decide ((attribution8.drop 0).take 4 = ["רבי", "יוסי", "בר'", "יהודה"]) else
  if p = «rabbi-yose-b-chanina» then decide ((attribution8.drop 20).take 4 = ["רבי", "יוסי", "בר'", "חנינא"]) else
  if p = «rabbi-hanan-bar-molada» then decide ((attribution9.drop 1).take 4 = ["רבי", "חנן", "בר", "מולדה"]) else
  false

theorem revision (f m : Prop) : (participant «rabbi-yose-b-yehudah» = true ∧
     participant «rabbi-yose-b-chanina» = true ∧
     participant «rabbi-hanan-bar-molada» = true) ∧
    ((combined «rav-huna» f m True ∧ ¬ combined «rav-huna» f m False) ↔ f ∧ m) := by
  refine ⟨by decide, ?_⟩
  unfold combined at *
  grind

theorem interest (f m w : Prop) : (participant «rabbi-yose-b-yehudah» = true ∧
     participant «rabbi-yose-b-chanina» = true ∧
     participant «rabbi-hanan-bar-molada» = true) ∧
    (((f ∨ m) ∧ w ∧ ¬ combined «rav-huna» f m w) ↔ w ∧ (f ↔ ¬m)) := by
  refine ⟨by decide, ?_⟩
  unfold combined at *
  grind

end Talmud.MealFunds
