import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.VineTimeline
open Catalog
set_option autoImplicit false

def future (p : Person) (d m a b : Nat) := p=«rabbi-yehoshua-b-hananyah» ∧ (d<m ∧ d<a ∧ d<b)

def attribution8 : List String := ["אמר", "לו", "רבי", "יהושע", "וכי", "מראין", "לו", "לאדם", "מה", "שהיה", "והלא", "אין", "מראין", "לו", "לאדם", "אלא", "מה", "שעתיד", "להיות", "אלא", "גפן", "זה", "תורה", "שלשה", "שריגים", "אלו", "משה", "ואהרן", "ומרים", "והיא", "כפורחת", "עלתה", "נצה", "אלו", "סנהדרין", "הבשילו", "אשכלותיה", "ענבים", "אלו", "הצדיקים", "שבכל", "דור", "ודור"]

def participant (p : Person) : Bool :=
  if p = «moses» then decide ((attribution8.drop 26).take 1 = ["משה"]) else
  if p = «aaron» then decide ((attribution8.drop 27).take 1 = ["ואהרן"]) else
  if p = «miriam» then decide ((attribution8.drop 28).take 1 = ["ומרים"]) else
  false

theorem reject (d m a b : Nat) (x : future «rabbi-yehoshua-b-hananyah» d m a b) : (participant «moses» = true ∧
     participant «aaron» = true ∧
     participant «miriam» = true) ∧
    (d+1≤min m (min a b) ∧ ¬future «rabbi-yehoshua-b-hananyah» d m a d) := by
  refine ⟨by decide, ?_⟩
  unfold future at *
  grind

theorem earlier (d m a b k : Nat) (x : future «rabbi-yehoshua-b-hananyah» d m a b) (y : k≤d) : (participant «moses» = true ∧
     participant «aaron» = true ∧
     participant «miriam» = true) ∧
    (future «rabbi-yehoshua-b-hananyah» k b a m ∧ ¬future «rabbi-yehoshua-b-hananyah» d b a k) := by
  refine ⟨by decide, ?_⟩
  unfold future at *
  grind

end Talmud.VineTimeline
