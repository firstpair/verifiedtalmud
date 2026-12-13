import VerifiedTalmud.Catalog

namespace Talmud.ManyLanguages
open Catalog

/- SOURCE: Shabbat 88b:3.
MODELING: Yohanan counts seventy language realizations per utterance. Counts are incidences, not distinct languages across all utterances. -/

def counted (p : Person) (words : Nat) (versions : Nat) := p=«rabbi-yochanan-b-napacha» ∧ versions=70*words

theorem additiveBatches (words : Nat) (versions : Nat) (other : Nat) (extra : Nat) : counted «rabbi-yochanan-b-napacha» words versions → counted «rabbi-yochanan-b-napacha» other extra → counted «rabbi-yochanan-b-napacha» (words+other) (versions+extra) := by
  unfold counted at *
  grind

theorem recoverOrder (words : Nat) (versions : Nat) (other : Nat) (extra : Nat) : counted «rabbi-yochanan-b-napacha» words versions → counted «rabbi-yochanan-b-napacha» other extra → (versions<extra ↔ words<other) := by
  unfold counted at *
  grind

end Talmud.ManyLanguages
