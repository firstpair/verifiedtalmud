import VerifiedTalmud.Catalog

/-!
SOURCE: Bava Batra 56a:2. Rabbah, Abaye and Rava order three intervening domains differently in interpreting separate transfers.
MODEL: Encode no barrier, beam, karmelit, private domain as 0,1,2,3.
-/
namespace Talmud.DomainBreaks
open Catalog

def splits (v : Person) (k : Nat) :=
  (if v=«rava» then 1 else if v=«abaye» then 2 else 3)≤k

theorem uniqueMiddle (k : Nat) :
    (splits «abaye» k ∧ ¬ splits «rabbah-b-nachmani» k) ↔ k=2 := by
  simp [splits,«abaye»,«rava»,«rabbah-b-nachmani»]; omega

theorem endpoints (k : Nat) :
    (splits «rava» k ↔ splits «rabbah-b-nachmani» k) ↔ k=0 ∨ k≥3 := by
  simp [splits,«rava»,«abaye»,«rabbah-b-nachmani»]; omega

theorem distinguish (i j : Nat) (hi : i≤3) (hj : j≤3)
    (a : splits «rava» i ↔ splits «rava» j)
    (b : splits «abaye» i ↔ splits «abaye» j)
    (c : splits «rabbah-b-nachmani» i ↔ splits «rabbah-b-nachmani» j) : i=j := by
  simp [splits,«rava»,«abaye»,«rabbah-b-nachmani»] at *; omega

end Talmud.DomainBreaks
