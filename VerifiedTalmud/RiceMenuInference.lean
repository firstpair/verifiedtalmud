import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.RiceMenuInference
open Catalog
set_option autoImplicit false

def reading (p : Person) (r c a : Prop) := p=«rav-ashi» ∧ ((r → ¬c) ∧ (a → c))

def attribution8 : List String := ["מאי", "שני", "תבשילין", "אמר", "רב", "הונא", "סילקא", "וארוזא", "רבא", "הוה", "מיהדר", "אסילקא", "וארוזא", "הואיל", "ונפיק", "מפומיה", "דרב", "הונא"]
def attribution9 : List String := ["אמר", "רב", "אשי", "שמע", "מינה", "דרב", "הונא", "לית", "דחייש", "להא", "דרבי", "יוחנן", "בן", "נורי", "דתניא", "רבי", "יוחנן", "בן", "נורי", "אומר", "אורז", "מין", "דגן", "הוא", "וחייבין", "על", "חימוצו", "כרת", "ואדם", "יוצא", "בו", "ידי", "חובתו", "בפסח"]

def participant (p : Person) : Bool :=
  if p = «rav-huna» then decide ((attribution8.drop 4).take 2 = ["רב", "הונא"]) else
  if p = «rava» then decide ((attribution8.drop 8).take 1 = ["רבא"]) else
  if p = «rabbi-yohanan-b-nuri» then decide ((attribution9.drop 15).take 4 = ["רבי", "יוחנן", "בן", "נורי"]) else
  false

theorem infer (r c a : Prop) (x : reading «rav-ashi» r c a) (y : r) : (participant «rav-huna» = true ∧
     participant «rava» = true ∧
     participant «rabbi-yohanan-b-nuri» = true) ∧
    (¬c ∧ ¬a) := by
  refine ⟨by decide, ?_⟩
  unfold reading at *
  grind

theorem converse : (participant «rav-huna» = true ∧
     participant «rava» = true ∧
     participant «rabbi-yohanan-b-nuri» = true) ∧
    (reading «rav-ashi» False False False ∧ reading «rav-ashi» True False False) := by
  refine ⟨by decide, ?_⟩
  unfold reading at *
  grind

end Talmud.RiceMenuInference
