import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Eruvin 10:1:2. One pair, or two according to Rabban Gamliel, one of each kind per pair.
MODEL: Minimum trips for used, loose pairs in safety. Allow a last single pair as on the permissive reading in §6.
-/
namespace Talmud.WornPairs
open Catalog

def enough (v : Person) (pairs trips : Nat) :=
  pairs ≤ trips * (if v = «rabban-gamliel» then 2 else 1)

theorem optimum (n k : Nat) :
    enough «rabban-gamliel» n k ↔ (n+1)/2 ≤ k := by
  simp [enough]; omega

theorem oddRemainder (n k : Nat) (h : enough «rabban-gamliel» n k)
    (minim : ¬ enough «rabban-gamliel» n (k-1)) :
    2*k-n = n%2 := by
  simp [enough] at *; omega

def exactLoads (v : Person) (pairs trips : Nat) :=
  pairs = trips * (if v = «rabban-gamliel» then 2 else 1)

theorem stricterReading (n : Nat) :
    (∃ k, exactLoads «rabban-gamliel» n k) ↔ n%2=0 := by
  constructor
  · rintro ⟨k,h⟩
    simp [exactLoads] at h; omega
  · intro h
    exact ⟨n/2, by simp [exactLoads]; omega⟩

theorem oneRemaining (n : Nat) (odd : n%2=1) :
    (∃ k, exactLoads «rabban-gamliel» (n-1) k ∧
       enough «rabban-gamliel» n (k+1) ∧ ¬ enough «rabban-gamliel» n k) := by
  exact ⟨n/2, by simp [exactLoads, enough]; omega⟩

end Talmud.WornPairs
