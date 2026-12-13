import VerifiedTalmud.Catalog

/-!
SOURCE: Kiddushin 82a:8. Abba Guryan of Sidon and Judah report distinct kinds of statements in Abba Gurya's name.
MODEL: Contrast a reported recommendation about a trade with a majority characterization of its members. Logical analysis of the camel-driver example only.
-/
namespace Talmud.TradeMajority
open Catalog

def account (first second : Person) (fit other : Nat) (recommended : Prop) :=
  first = «abba-gurion-a-man-of-sidon» ∧ second = «rabbi-yehudah-b-ilai» ∧
    ¬ recommended ∧ other < fit

theorem minimum (n k : Nat) :
    (∃ m, account «abba-gurion-a-man-of-sidon» «rabbi-yehudah-b-ilai» k m False ∧ k+m=n)
      ↔ n/2+1 ≤ k ∧ k ≤ n := by
  simp [account]
  constructor
  · rintro ⟨m,h⟩; omega
  · intro h; exact ⟨n-k,by omega,by omega⟩

theorem rejectsBridge (fit other : Nat) (r : Prop)
    (h : account «abba-gurion-a-man-of-sidon» «rabbi-yehudah-b-ilai» fit other r) :
    ¬ (other < fit → r) := by
  exact fun f => h.2.2.1 (f h.2.2.2)

end Talmud.TradeMajority
