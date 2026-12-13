import VerifiedTalmud.Catalog
/-! 15a:6. Integer gaps in handbreadths, applying the strict test between adjacent reeds. -/
namespace Talmud.ReedDistances
open Catalog

def accepted (q r : Person) (gaps : List Nat) :=
  q = «abaye» ∧ r = «rabbah-b-nachmani» ∧ ∀ g ∈ gaps, g < 3
theorem join (a b : List Nat) : accepted «abaye» «rabbah-b-nachmani» (a++b) ↔
    accepted «abaye» «rabbah-b-nachmani» a ∧ accepted «abaye» «rabbah-b-nachmani» b := by
  simp [accepted]; grind
theorem bound (gs : List Nat) (h : accepted «abaye» «rabbah-b-nachmani» gs) :
    gs.sum ≤ 2 * gs.length := by
  simp [accepted] at h
  induction gs with
  | nil => simp
  | cons x xs ih =>
    simp at h
    have := ih h.2
    simp; omega
theorem totalInsufficient : [1,3].sum = [2,2].sum ∧ accepted «abaye» «rabbah-b-nachmani» [2,2] ∧ ¬ accepted «abaye» «rabbah-b-nachmani» [1,3] := by
  simp [accepted]

end Talmud.ReedDistances
