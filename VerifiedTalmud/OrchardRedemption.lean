import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.OrchardRedemption
open Catalog
set_option autoImplicit false

def valuation (p : Person) (a t r : Nat) := p=«rav-huna» ∧ (r=50*a+t)

def attribution8 : List String := ["איתיביה", "רב", "נחמן", "לרב", "הונא", "אחד", "המקדיש", "בחולת", "המחוז", "ואחד", "המקדיש", "בפרדיסות", "סבסטי", "נותן", "בית", "זרע", "חומר", "שעורים", "בחמשים", "שקל", "כסף", "א\"ל", "ראויה", "לפרדיסות", "קאמינא"]

def participant (p : Person) : Bool :=
  if p = «rav-nachman-b-yaakov» then decide ((attribution8.drop 1).take 2 = ["רב", "נחמן"]) else
  false

theorem premium (a t r : Nat) (h : valuation «rav-huna» a t r) : (participant «rav-nachman-b-yaakov» = true) ∧
    ((50*a<r ↔ 0<t) ∧ (50*a=r ↔ t=0)) := by
  refine ⟨by decide, ?_⟩
  unfold valuation at *
  grind

theorem exchange (a b t u : Nat) (h : valuation «rav-huna» a t b) (k : valuation «rav-huna» (a+1) u b) : (participant «rav-nachman-b-yaakov» = true) ∧
    (t=u+50) := by
  refine ⟨by decide, ?_⟩
  unfold valuation at *
  grind

end Talmud.OrchardRedemption
