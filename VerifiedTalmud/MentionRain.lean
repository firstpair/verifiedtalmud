import VerifiedTalmud.Catalog

namespace Talmud.MentionRain
open Catalog
set_option autoImplicit false

def mention (p : Person) (d l : Nat) := p=«rabbi-eliezer-b-hyrcanus» ∧ 1≤d ∨ p=«rabbi-yehoshua-b-hananyah» ∧ l≤d

theorem gap (d l : Nat) : (mention «rabbi-eliezer-b-hyrcanus» d l ∧ ¬mention «rabbi-yehoshua-b-hananyah» d l) ↔ 1≤d ∧ d<l := by
  have distinct : «rabbi-eliezer-b-hyrcanus» ≠ «rabbi-yehoshua-b-hananyah» := by decide
  unfold mention at *
  grind

theorem last (d l : Nat) : (mention «rabbi-eliezer-b-hyrcanus» d l ∧ ¬mention «rabbi-yehoshua-b-hananyah» d l ∧ mention «rabbi-yehoshua-b-hananyah» (d+1) l) ↔ 1≤d ∧ d+1=l := by
  have distinct : «rabbi-eliezer-b-hyrcanus» ≠ «rabbi-yehoshua-b-hananyah» := by decide
  unfold mention at *
  grind

end Talmud.MentionRain
