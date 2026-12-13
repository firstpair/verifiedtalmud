import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Shevuot 3:5:2. Abba transmits Samuel's future-to-past restriction. Phylacteries are challenged as a separate source.
MODEL: Treat a separate source as an exception to the inference, without deciding the full list of qualifying oaths.
-/
namespace Talmud.PastOathException
open Catalog

def fits (v : Person) (future past special : Prop) :=
  v=«shmuel-(amora)» ∧ (¬special → ¬future → ¬past)

theorem required (f p s : Prop) (h : fits «shmuel-(amora)» f p s) (k : p) :
    f ∨ s := by
  unfold fits at h; grind

theorem unique (s : Prop) :
    fits «shmuel-(amora)» False True s ↔ s := by
  simp [fits]

end Talmud.PastOathException
