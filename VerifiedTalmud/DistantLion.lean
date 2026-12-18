import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.DistantLion
open Catalog
set_option autoImplicit false

def approach (p : Person) (a b : Nat) := p=«rabbi-yehoshua-b-hananyah» ∧ (a=400 ∧ b=300)

def attribution9 : List String := ["אמר", "ליה", "קיסר", "לר'", "יהושע", "בן", "חנניה", "אלהיכם", "כאריה", "מתיל", "דכתיב", "(עמוס", "ג,", "ח)", "אריה", "שאג", "מי", "לא", "יירא", "מאי", "רבותיה", "פרשא", "קטיל", "אריא", "אמר", "ליה", "לאו", "כהאי", "אריא", "מתיל", "כאריא", "דבי", "עילאי", "מתיל", "אמר", "ליה", "בעינא", "דמיחזית", "ליה", "ניהלי", "אמר", "ליה", "לא", "מצית", "חזית", "ליה", "אמר", "ליה", "איברא", "חזינא", "ליה", "בעא", "רחמי", "אתעקר", "מדוכתיה"]

def participant (p : Person) : Bool :=
  if p = «caesar1» then decide ((attribution9.drop 2).take 1 = ["קיסר"]) else
  false

theorem fraction (a b : Nat) (h : approach «rabbi-yehoshua-b-hananyah» a b) : (participant «caesar1» = true) ∧
    (4*b=3*a ∧ a-b<b) := by
  refine ⟨by decide, ?_⟩
  unfold approach at *
  grind

theorem retreat (a b : Nat) (h : approach «rabbi-yehoshua-b-hananyah» a b) (d : Nat) (j : b+d≥a) : (participant «caesar1» = true) ∧
    (d≥100 ∧ (d=100 ↔ b+d=a)) := by
  refine ⟨by decide, ?_⟩
  unfold approach at *
  grind

end Talmud.DistantLion
