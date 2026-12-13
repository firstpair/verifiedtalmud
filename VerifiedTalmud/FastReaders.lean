import VerifiedTalmud.Catalog

/-!
SOURCE: Megillah 22b:5. Rav Ashi's proposal in 22b:4 encounters two readings of the Ninth of Av.
MODEL: count Torah readers alone, on the four weekdays explicitly compared.
-/
namespace Talmud.FastReaders
open Catalog

def count (v : Person) (n : Nat) :=
  (v = «rav-ashi» ∧ n=4) ∨ (v = «rabbi-yose-b-chalafta» ∧ n=3)

def initial (regular : Bool) := if regular then 3 else 1

theorem incompatible (n : Nat) (h : count «rav-ashi» n) (regular : Bool) :
    n > initial regular ∧ ¬ count «rabbi-yose-b-chalafta» n := by
  simp [count,«rav-ashi»,«rabbi-yose-b-chalafta»] at *
  cases regular <;> simp [initial] <;> omega

theorem distinguishingDay (n : Nat) (h : count «rabbi-yose-b-chalafta» n) (regular : Bool) :
    (initial regular=n ↔ regular=true) ∧
    (n-initial regular=2 ↔ regular=false) := by
  simp [count,«rav-ashi»,«rabbi-yose-b-chalafta»] at *
  cases regular <;> simp [initial] <;> omega

end Talmud.FastReaders
