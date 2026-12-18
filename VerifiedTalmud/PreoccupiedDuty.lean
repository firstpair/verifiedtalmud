import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.PreoccupiedDuty
open Catalog
set_option autoImplicit false

def pending (p : Person) (d u : Nat) := p=«rabbi-yehoshua-b-hananyah» ∧ (u<d)

def attribution10 : List String := ["אחד", "למולו", "בע\"ש", "ואחד", "למול", "בשבת", "ושכח", "ומל", "את", "של", "ע\"ש", "בשבת", "רבי", "אליעזר", "מחייב", "חטאת", "ור'", "יהושע", "פוטר"]

def participant (p : Person) : Bool :=
  if p = «rabbi-eliezer-b-hyrcanus» then decide ((attribution10.drop 12).take 3 = ["רבי", "אליעזר", "מחייב"]) else
  false

theorem last (d u : Nat) (x : pending «rabbi-yehoshua-b-hananyah» d u) : (participant «rabbi-eliezer-b-hyrcanus» = true) ∧
    (¬pending «rabbi-yehoshua-b-hananyah» d (u+1) ↔ d=u+1) := by
  refine ⟨by decide, ?_⟩
  unfold pending at *
  grind

theorem error (d u k : Nat) (x : pending «rabbi-yehoshua-b-hananyah» d u) : (participant «rabbi-eliezer-b-hyrcanus» = true) ∧
    (pending «rabbi-yehoshua-b-hananyah» d (u+k) ↔ k<d-u) := by
  refine ⟨by decide, ?_⟩
  unfold pending at *
  grind

end Talmud.PreoccupiedDuty
