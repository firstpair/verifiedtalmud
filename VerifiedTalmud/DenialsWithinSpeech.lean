import VerifiedTalmud.Catalog

namespace Talmud.DenialsWithinSpeech
open Catalog

/- SOURCE: Shevuot 32a:16–18.
MODELING: Compare exact simultaneity and Rabbi Yohanan's short-interval suggestion for the two denials. Order their reference times and let the window be an inclusive maximal gap. Do not identify it with the sum of both speeches. -/

def exactTime (p : Person) (first : Nat) (second : Nat) := p=«rav-chisda» ∧ second=first

def shortTime (p : Person) (first : Nat) (second : Nat) (window : Nat) := p=«rabbi-yochanan-b-napacha» ∧ first≤second ∧ second≤first+window

theorem addedPairs (first : Nat) (second : Nat) (window : Nat) : shortTime «rabbi-yochanan-b-napacha» first second window ∧ ¬exactTime «rav-chisda» first second ↔ first<second ∧ second-first≤window := by
  unfold exactTime shortTime at *
  grind

theorem variantGreetings (first : Nat) (second small large : Nat) : small≤large → (shortTime «rabbi-yochanan-b-napacha» first second large ∧ ¬shortTime «rabbi-yochanan-b-napacha» first second small ↔ first+small<second ∧ second≤first+large) := by
  unfold shortTime at *
  grind

end Talmud.DenialsWithinSpeech
