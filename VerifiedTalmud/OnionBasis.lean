import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.OnionBasis
open Catalog
set_option autoImplicit false

def basis (p : Person) (a g b : Nat) := p=«rabbi-yochanan-b-napacha» ∧ g>a ∧ b=a+g

def attribution4 : List String := ["תפשוט", "ליה", "מהא", "דאמר", "רבי", "יצחק", "אמר", "ר'", "יוחנן", "ליטרא", "בצל", "שתיקנו", "וזרעו", "מתעשר", "לפי", "כולו"]

def participant (p : Person) : Bool :=
  if p = «rabbi-yitzhak» then decide ((attribution4.drop 3).take 3 = ["דאמר", "רבי", "יצחק"]) else
  false

theorem extra (a g b : Nat) (x : basis «rabbi-yochanan-b-napacha» a g b) : (participant «rabbi-yitzhak» = true) ∧
    (b-g=a ∧ 2*a<b) := by
  refine ⟨by decide, ?_⟩
  unfold basis at *
  grind

theorem partition (a g b c : Nat) (x : basis «rabbi-yochanan-b-napacha» a g b) : (participant «rabbi-yitzhak» = true) ∧
    ((b=g+c ↔ c=a) ∧ (b=g ↔ a=0)) := by
  refine ⟨by decide, ?_⟩
  unfold basis at *
  grind

end Talmud.OnionBasis
