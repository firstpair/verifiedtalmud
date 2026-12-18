import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.NursingCondition
open Catalog
set_option autoImplicit false

def elapsed (p : Person) (explicitTwoYears : Prop) (age : Nat) :=
  24 ≤ age ∨ (p = «rabbi-yehudah-b-ilai» ∧ ¬explicitTwoYears ∧ 18 ≤ age)

def attribution11 : List String := ["רבן", "שמעון", "בן", "גמליאל", "אומר", "כזה", "גט", "כלל", "אמר", "רבן", "שמעון", "בן", "גמליאל", "כל", "עכבה", "שאינה", "הימנה", "הרי", "זה", "גט:"]

def participant (p : Person) : Bool :=
  if p = «rabban-shimon-b-gamliel-(ii)» then decide ((attribution11.drop 0).take 5 = ["רבן", "שמעון", "בן", "גמליאל", "אומר"]) else
  false

theorem between (a : Nat) :
    (participant «rabban-shimon-b-gamliel-(ii)» = true) ∧
    (elapsed «rabbi-yehudah-b-ilai» False a ∧ ¬elapsed «rabbi-yehudah-b-ilai» True a ↔ 18 ≤ a ∧ a < 24) := by
  refine ⟨by decide, ?_⟩
  unfold elapsed at *
  grind

theorem converge (a n : Nat) (h : elapsed «rabbi-yehudah-b-ilai» False a) :
    (participant «rabban-shimon-b-gamliel-(ii)» = true) ∧
    (24-a ≤ 6 ∧ (elapsed «rabbi-yehudah-b-ilai» True (a+n) ↔ 24-a ≤ n)) := by
  refine ⟨by decide, ?_⟩
  unfold elapsed at *
  grind

end Talmud.NursingCondition
