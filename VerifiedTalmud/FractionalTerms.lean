import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Shabbat 9:3:3. Akiva completes the missing portion of the first term from a sixth rather than counting a partial term as full.
MODEL: Equal normalized units per term, measuring only completion of five full terms, without a claim about unequal seasonal hours.
-/
namespace Talmud.FractionalTerms
open Catalog

def complete (v : Person) (size missed sixth : Nat) :=
  v=«rabbi-akiva» ∧ missed<size ∧ size-missed+4*size+sixth=5*size

theorem makeup (n m x : Nat) :
    complete «rabbi-akiva» n m x ↔ m<n ∧ x=m := by
  simp [complete]; omega

theorem fixed (n x : Nat) (h : 1<n) :
    ¬∀ m, m<n → complete «rabbi-akiva» n m x := by
  intro k; have a:=(makeup n 0 x).mp (k 0 (by omega)); have b:=(makeup n 1 x).mp (k 1 h); omega

end Talmud.FractionalTerms
