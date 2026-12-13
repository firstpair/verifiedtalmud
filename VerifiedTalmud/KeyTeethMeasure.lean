import VerifiedTalmud.Catalog

namespace Talmud.KeyTeethMeasure
open Catalog

/- SOURCE: Shabbat 81a:1–2.
MODELING: Use Ulla's interpretation of Yehuda's bone measure. Compare the three thresholds in common units under the two orderings suggested by the objection. -/

def reading (p : Person) (amount : Nat) (tooth : Nat) := p=«rabbi-yehudah-b-ilai» ∧ tooth≤amount

def utensil (amount : Nat) (spoon : Nat) := spoon≤amount

def fullKey (amount : Nat) (key : Nat) := key≤amount

theorem reversingTheComparison (amount : Nat) (tooth : Nat) (spoon : Nat) (key : Nat) : tooth≤amount → amount<spoon → spoon<key → reading «rabbi-yehudah-b-ilai» amount tooth ∧ ¬utensil amount spoon ∧ ¬fullKey amount key := by
  unfold reading utensil fullKey at *
  grind

theorem whatASpoonSufficesFor (tooth : Nat) (spoon : Nat) (key : Nat) : tooth<spoon → spoon<key → reading «rabbi-yehudah-b-ilai» spoon tooth ∧ utensil spoon spoon ∧ ¬fullKey spoon key := by
  unfold reading utensil fullKey at *
  grind

end Talmud.KeyTeethMeasure
