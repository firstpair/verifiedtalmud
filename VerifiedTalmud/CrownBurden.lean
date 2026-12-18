import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.CrownBurden
open Catalog
set_option autoImplicit false

def burden (p : Person) (w s l : Nat) := p=«rabbi-yose-b-chanina» ∧ (s+l=w)

def attribution15 : List String := ["משקלה", "ככר", "זהב", "היכי", "מצי", "מנח", "לה", "אמר", "רב", "יהודה", "אמר", "רב", "ראויה", "לנוח", "על", "ראש", "דוד", "רבי", "יוסי", "ברבי", "חנינא", "אמר", "אבן", "שואבת", "היתה", "בה", "דהות", "דרא", "לה", "רבי", "אלעזר", "אמר", "אבן", "יקרה", "היתה", "בה", "ששוה", "ככר", "זהב:"]

def participant (p : Person) : Bool :=
  if p = «rav-yehudah-b-yechezkel» then decide ((attribution15.drop 8).take 2 = ["רב", "יהודה"]) else
  if p = «rav» then decide ((attribution15.drop 10).take 3 = ["אמר", "רב", "ראויה"]) else
  if p = «king-david» then decide ((attribution15.drop 16).take 1 = ["דוד"]) else
  if p = «rabbi-elazar-b-pedat» then decide ((attribution15.drop 29).take 2 = ["רבי", "אלעזר"]) else
  false

theorem reduce (w s l m : Nat) (x : burden «rabbi-yose-b-chanina» w s l) (h : m≤w) : (participant «rav-yehudah-b-yechezkel» = true ∧
     participant «rav» = true ∧
     participant «king-david» = true ∧
     participant «rabbi-elazar-b-pedat» = true) ∧
    ((l≤m ↔ w-m≤s) ∧ (s≤w)) := by
  refine ⟨by decide, ?_⟩
  unfold burden at *
  grind

theorem alternatives (w s l : Nat) (x : burden «rabbi-yose-b-chanina» w s l) : (participant «rav-yehudah-b-yechezkel» = true ∧
     participant «rav» = true ∧
     participant «king-david» = true ∧
     participant «rabbi-elazar-b-pedat» = true) ∧
    ((l=0 ↔ w=s) ∧ (l=w ↔ s=0)) := by
  refine ⟨by decide, ?_⟩
  unfold burden at *
  grind

end Talmud.CrownBurden
