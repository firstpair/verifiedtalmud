import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.CombinedCarrying
open Catalog

/- SOURCE: Shabbat 92b:11.
MODELING: Test whether there is liability in the joint action, without allocating the mixed case to an individual. The alternative chains of transmission remain open. -/

def yehuda (p : Person) (leftAble : Prop) (rightAble : Prop) := p=«rabbi-yehudah-b-ilai» ∧ ¬(leftAble ∧ rightAble)

def simeon (p : Person) (leftAble : Prop) (rightAble : Prop) := p=«shimon-bar-yochai» ∧ ¬(leftAble ↔ rightAble)

def attribution11 : List String := ["גמ׳", "אמר", "רב", "יהודה", "אמר", "רב", "ואמרי", "לה", "אמר", "אביי", "ואמרי", "לה", "במתניתא", "תנא", "זה", "יכול", "וזה", "יכול", "רבי", "מאיר", "מחייב", "ור'", "יהודה", "ור'", "שמעון", "פוטרים", "זה", "אינו", "יכול", "וזה", "אינו", "יכול", "רבי", "יהודה", "ור'", "מאיר", "מחייבים", "ורבי", "שמעון", "פוטר", "זה", "יכול", "וזה", "אינו", "יכול", "דברי", "הכל", "חייב"]

def participant (p : Person) : Bool :=
  if p = «rav-yehudah-b-yechezkel» then decide ((attribution11.drop 1).take 3 = ["אמר", "רב", "יהודה"]) else
  if p = «rav» then decide ((attribution11.drop 4).take 3 = ["אמר", "רב", "ואמרי"]) else
  if p = «abaye» then decide ((attribution11.drop 8).take 2 = ["אמר", "אביי"]) else
  if p = «rabbi-meir» then decide ((attribution11.drop 18).take 4 = ["רבי", "מאיר", "מחייב", "ור'"]) else
  false

theorem twoInsufficientCarriers (leftAble : Prop) (rightAble : Prop) : (participant «rav-yehudah-b-yechezkel» = true ∧
     participant «rav» = true ∧
     participant «abaye» = true ∧
     participant «rabbi-meir» = true) ∧
    (yehuda «rabbi-yehudah-b-ilai» leftAble rightAble ∧ ¬simeon «shimon-bar-yochai» leftAble rightAble ↔ ¬leftAble ∧ ¬rightAble) := by
  refine ⟨by decide, ?_⟩
  unfold yehuda simeon at *
  grind

theorem twoSufficientCarriers (leftAble : Prop) (rightAble : Prop) : (participant «rav-yehudah-b-yechezkel» = true ∧
     participant «rav» = true ∧
     participant «abaye» = true ∧
     participant «rabbi-meir» = true) ∧
    (¬yehuda «rabbi-yehudah-b-ilai» leftAble rightAble ∧ ¬simeon «shimon-bar-yochai» leftAble rightAble ↔ leftAble ∧ rightAble) := by
  refine ⟨by decide, ?_⟩
  unfold yehuda simeon at *
  grind

end Talmud.CombinedCarrying
