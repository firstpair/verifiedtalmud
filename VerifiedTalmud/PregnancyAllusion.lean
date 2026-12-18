import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.PregnancyAllusion
open Catalog
set_option autoImplicit false

def threshold (p : Person) (n t : Nat) := p=«rabbi-meir» ∧ (t=9 ∧ (n=7 ∨ n=9))

def attribution17 : List String := ["מעוברת", "משיודע", "עוברה", "וכמה", "הכרת", "העובר", "סומכוס", "אומר", "משום", "רבי", "מאיר", "שלשה", "חדשים", "ואע\"פ", "שאין", "ראיה", "לדבר", "זכר", "לדבר", "שנאמר", "(בראשית", "לח,", "כד)", "ויהי", "כמשלש", "חדשים", "וגומר"]

def participant (p : Person) : Bool :=
  if p = «sumkhos» then decide ((attribution17.drop 6).take 1 = ["סומכוס"]) else
  false

theorem distinguish (n t : Nat) (x : threshold «rabbi-meir» n t) : (participant «sumkhos» = true) ∧
    (n=t ↔ n=9) := by
  refine ⟨by decide, ?_⟩
  unfold threshold at *
  grind

theorem seven (n t : Nat) (x : threshold «rabbi-meir» n t) (y : n≠t) : (participant «sumkhos» = true) ∧
    (t-n=2 ∧ n=7) := by
  refine ⟨by decide, ?_⟩
  unfold threshold at *
  grind

end Talmud.PregnancyAllusion
