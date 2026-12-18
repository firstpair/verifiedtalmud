import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.PromisedField
open Catalog
set_option autoImplicit false

def argument (p : Person) (u s b : Prop) := p=«rava» ∧ ((b ↔ ¬s ∨ u))

def attribution3 : List String := ["אמר", "רבא", "מסתברא", "מלתא", "דרב", "בשדה", "סתם", "אבל", "בשדה", "זו", "לא", "מי", "יימר", "דמזבין", "לה", "ניהליה"]
def attribution4 : List String := ["והאלהים", "אמר", "רב", "אפי'", "בשדה", "זו", "מכדי", "רב", "כמאן", "אמרה", "לשמעתי'", "כר\"מ", "דאמר", "אדם", "מקנה", "דבר", "שלא", "בא", "לעולם"]

def participant (p : Person) : Bool :=
  if p = «rav» then decide ((attribution3.drop 4).take 1 = ["דרב"]) else
  if p = «rabbi-meir» then decide ((attribution4.drop 11).take 1 = ["כר\"מ"]) else
  false

theorem specified (u s b : Prop) (x : argument «rava» u s b) (y : s) : (participant «rav» = true ∧
     participant «rabbi-meir» = true) ∧
    (b ↔ u) := by
  refine ⟨by decide, ?_⟩
  unfold argument at *
  grind

theorem scope (u : Prop) : (participant «rav» = true ∧
     participant «rabbi-meir» = true) ∧
    (argument «rava» u False True ∧ (¬argument «rava» u True True ↔ ¬u)) := by
  refine ⟨by decide, ?_⟩
  unfold argument at *
  grind

end Talmud.PromisedField
