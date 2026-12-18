import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.GeeseMarket
open Catalog
set_option autoImplicit false

def market (p : Person) (a b : Nat) := p=«rav-huna» ∧ (a≥100 ∧ b<1)

def attribution18 : List String := ["אמר", "רב", "הונא", "זמרא", "דנגדי", "ודבקרי", "שרי", "דגרדאי", "אסיר", "רב", "הונא", "בטיל", "זמרא", "קם", "מאה", "אווזי", "בזוזא", "ומאה", "סאה", "חיטי", "בזוזא", "ולא", "איבעי", "אתא", "רב", "חסדא", "זלזיל", "ביה", "איבעאי", "אווזא", "בזוזא", "ולא", "משתכח"]

def participant (p : Person) : Bool :=
  if p = «rav-chisda» then decide ((attribution18.drop 24).take 2 = ["רב", "חסדא"]) else
  false

theorem drop (a b : Nat) (h : market «rav-huna» a b) : (participant «rav-chisda» = true) ∧
    (b=0 ∧ a-b≥100) := by
  refine ⟨by decide, ?_⟩
  unfold market at *
  grind

theorem budget (a b k : Nat) (h : market «rav-huna» a b) (x : 0<k) (y : k≤100) : (participant «rav-chisda» = true) ∧
    (k≤a ∧ b<k) := by
  refine ⟨by decide, ?_⟩
  unfold market at *
  grind

end Talmud.GeeseMarket
