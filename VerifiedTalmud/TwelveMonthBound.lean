import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.TwelveMonthBound
open Catalog
set_option autoImplicit false

def possible (p : Person) (b s t : Nat) := p=«rav-huna» ∧ b≤s ∧ s≤t ∧ t-b<12

def attribution15 : List String := ["אמר", "רב", "הונא", "כל", "בריה", "שאין", "בו", "עצם", "אינו", "מתקיים", "י\"ב", "חדש", "אמר", "רב", "פפא", "שמע", "מינה", "מדרב", "הונא", "הא", "דאמר", "שמואל", "קישות", "שהתליע", "באיביה", "אסורה"]

def participant (p : Person) : Bool :=
  if p = «rav-pappa» then decide ((attribution15.drop 13).take 2 = ["רב", "פפא"]) else
  if p = «shmuel-(amora)» then decide ((attribution15.drop 20).take 2 = ["דאמר", "שמואל"]) else
  false

theorem cutoff (b s t : Nat) (a : possible «rav-huna» b s t) : (participant «rav-pappa» = true ∧
     participant «shmuel-(amora)» = true) ∧
    (t-s<12 ∧ (b>t-12 ∨ t<12)) := by
  refine ⟨by decide, ?_⟩
  unfold possible at a
  omega

theorem last (b s t k : Nat) (a : possible «rav-huna» b s t) : (participant «rav-pappa» = true ∧
     participant «shmuel-(amora)» = true) ∧
    (possible «rav-huna» b s (t+k) ↔ k<12-(t-b)) := by
  refine ⟨by decide, ?_⟩
  unfold possible at *
  grind

end Talmud.TwelveMonthBound
