import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.RepeatedTouch
open Catalog
set_option autoImplicit false

def pieces (p : Person) (a b t : Nat) := p=«rabbi-dosa-b-harkinas» ∧ (a<t ∧ b<t ∧ t≤a+b)

def attribution4 : List String := ["ורבי", "יוחנן", "אמר", "אין", "נוגע", "וחוזר", "ונוגע", "ואזדא", "רבי", "יוחנן", "לטעמיה", "דאמר", "רבי", "יוחנן", "רבי", "ישמעאל", "ורבי", "דוסא", "בן", "הרכינס", "אמרו", "דבר", "אחד"]

def participant (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((attribution4.drop 0).take 2 = ["ורבי", "יוחנן"]) else
  if p = «rabbi-yishmael-b-elisha» then decide ((attribution4.drop 14).take 2 = ["רבי", "ישמעאל"]) else
  false

theorem both (a b t : Nat) (x : pieces «rabbi-dosa-b-harkinas» a b t) : (participant «rabbi-yochanan-b-napacha» = true ∧
     participant «rabbi-yishmael-b-elisha» = true) ∧
    (0<a ∧ 0<b ∧ t-a≤b ∧ t-b≤a) := by
  refine ⟨by decide, ?_⟩
  unfold pieces at *
  grind

theorem boundary (a b t : Nat) (x : pieces «rabbi-dosa-b-harkinas» a b t) : (participant «rabbi-yochanan-b-napacha» = true ∧
     participant «rabbi-yishmael-b-elisha» = true) ∧
    ((pieces «rabbi-dosa-b-harkinas» a (t-a) t) ∧ (a+b=t ↔ b=t-a)) := by
  refine ⟨by decide, ?_⟩
  unfold pieces at *
  grind

end Talmud.RepeatedTouch
