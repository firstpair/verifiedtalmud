import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.OrdinaryBowingCount
open Catalog

/- SOURCE: Berakhot 34a:14–15.
MODELING: For Bar Kappara's ordinary worshipper count beginning and end of each of two distinct designated blessings once. Compare bowing at every blessing. -/

def practice (p : Person) (blessings : Nat) (selected : Nat) (bows : Nat) := p=«bar-kappara» ∧ selected=2 ∧ selected≤blessings ∧ bows=2*selected

def attribution15 : List String := ["אר\"ש", "בן", "פזי", "אריב\"ל", "משום", "בר", "קפרא", "הדיוט", "כמו", "שאמרנו"]

def participant (p : Person) : Bool :=
  if p = «rabbi-shimon-b-pazzi» then decide ((attribution15.drop 0).take 3 = ["אר\"ש", "בן", "פזי"]) else
  if p = «rabbi-yehoshua-b-levi» then decide ((attribution15.drop 3).take 1 = ["אריב\"ל"]) else
  false

theorem excessAtAllEndpoints (blessings : Nat) (selected : Nat) (bows : Nat) : (participant «rabbi-shimon-b-pazzi» = true ∧
     participant «rabbi-yehoshua-b-levi» = true) ∧
    (practice «bar-kappara» blessings selected bows → 2*blessings-bows=2*(blessings-2)) := by
  refine ⟨by decide, ?_⟩
  unfold practice at *
  grind

theorem whenCountsConcealPractice (blessings : Nat) (selected : Nat) (bows : Nat) : (participant «rabbi-shimon-b-pazzi» = true ∧
     participant «rabbi-yehoshua-b-levi» = true) ∧
    (practice «bar-kappara» blessings selected bows → (bows=2*blessings ↔ blessings=2)) := by
  refine ⟨by decide, ?_⟩
  unfold practice at *
  grind

end Talmud.OrdinaryBowingCount
