import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.OathVesting
open Catalog

/- SOURCE: Bava Metzia 35b:6–7.
MODELING: Compare acquisition on the oath with Abaye’s acquisition at death. Assume the oath is later and other conditions satisfied. -/

def initial (oath : Nat) (query : Nat) := oath≤query

def reply (p : Person) (demise : Nat) (query : Nat) := p=abaye ∧ demise≤query

def attribution6 : List String := ["גמ׳", "א\"ל", "רב", "אידי", "בר", "אבין", "לאביי", "מכדי", "שוכר", "במאי", "קני", "להאי", "פרה", "בשבועה"]

def participant (p : Person) : Bool :=
  if p = «rav-idi-bar-avin-unspecified» then decide ((attribution6.drop 2).take 4 = ["רב", "אידי", "בר", "אבין"]) else
  false

theorem interveningEntitlement (demise : Nat) (oath : Nat) (query : Nat) : (participant «rav-idi-bar-avin-unspecified» = true) ∧
    (reply abaye demise query ∧ ¬initial oath query ↔ demise≤query ∧ query<oath) := by
  refine ⟨by decide, ?_⟩
  unfold initial reply at *
  grind

theorem postponement (demise : Nat) (oath : Nat) (query : Nat) : (participant «rav-idi-bar-avin-unspecified» = true) ∧
    (demise≤oath → (initial oath query ∧ ¬initial (oath+1) query ∧ reply abaye demise query ↔ query=oath)) := by
  refine ⟨by decide, ?_⟩
  unfold initial reply at *
  grind

end Talmud.OathVesting
