import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.BarnReports
open Catalog
set_option autoImplicit false

def decree (p : Person) (c g : Nat) := p=«rabbi-yehudah-b-ilai» ∧ (c=1 ∧ g≤1 ∧ c≤g)

def attribution1 : List String := ["כל", "השערים", "שהיו", "שם", "לא", "היה", "להם", "מזוזה", "חוץ", "משער", "ניקנור", "שלפנים", "ממנו", "לשכת", "פרהדרין"]

def participant (p : Person) : Bool :=
  if p = «nikanor» then decide ((attribution1.drop 10).take 1 = ["ניקנור"]) else
  false

theorem nested (c g : Nat) (x : decree «rabbi-yehudah-b-ilai» c g) : (participant «nikanor» = true) ∧
    (c=g ∧ ¬ decree «rabbi-yehudah-b-ilai» c (g+1)) := by
  refine ⟨by decide, ?_⟩
  unfold decree at *
  grind

theorem joint (c : Nat) (h : c=1) : (participant «nikanor» = true) ∧
    (decree «rabbi-yehudah-b-ilai» c c ∧ ¬ decree «rabbi-yehudah-b-ilai» c 0) := by
  refine ⟨by decide, ?_⟩
  unfold decree at *
  grind

end Talmud.BarnReports
