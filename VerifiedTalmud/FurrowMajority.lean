import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Kilayim 2:4:1–3.
MODEL: Interpret fifty cubits as a lower bound and 'most' as strict
majority. Work with integral spans of a single bed. Never supply a
cutoff distinguishing small from large fields.
-/

namespace Talmud.FurrowMajority
open Catalog

def span (reporter authority : Person) (large : Bool) (length worked : Nat) : Prop :=
  reporter = «rabbi-elazar-b-shimon» ∧ authority = «abba-yose-b-johanan-from-yanoah» ∧
  worked ≤ length ∧ (if large then 50 ≤ worked else length < 2*worked)

theorem leastSmall (n k : Nat) :
    span «rabbi-elazar-b-shimon» «abba-yose-b-johanan-from-yanoah» false n k ↔
    n/2+1 ≤ k ∧ k ≤ n := by
  simp [span]
  omega

theorem fixedButMinority (n : Nat) :
    (∃ k, span «rabbi-elazar-b-shimon» «abba-yose-b-johanan-from-yanoah» true n k ∧
      ¬ span «rabbi-elazar-b-shimon» «abba-yose-b-johanan-from-yanoah» false n k) ↔
    100 ≤ n := by
  constructor
  · rintro ⟨k,h,e⟩
    simp [span] at h e
    omega
  · intro h
    exact ⟨50,by simp [span]; omega⟩

theorem majorityBelowFifty (n : Nat) :
    (∃ k, span «rabbi-elazar-b-shimon» «abba-yose-b-johanan-from-yanoah» false n k ∧
      k < 50) ↔ 0 < n ∧ n ≤ 97 := by
  constructor
  · rintro ⟨k,h,e⟩
    simp [span] at h
    omega
  · intro h
    exact ⟨n/2+1,by simp [span]; omega⟩

theorem coincidentTests (n : Nat) (hn : 0 < n) :
    (∀ k, span «rabbi-elazar-b-shimon» «abba-yose-b-johanan-from-yanoah» true n k ↔
       span «rabbi-elazar-b-shimon» «abba-yose-b-johanan-from-yanoah» false n k) ↔
    n = 98 ∨ n = 99 := by
  constructor
  · intro h
    have e := h 50
    have f := h (n/2+1)
    simp [span] at e f
    omega
  · intro h k
    simp [span]
    omega

theorem noFixedReplacement (k : Nat) :
    ∃ n, k ≤ n ∧ ¬ span «rabbi-elazar-b-shimon» «abba-yose-b-johanan-from-yanoah» false n k := by
  exact ⟨2*k+1,by simp [span]; omega⟩

end Talmud.FurrowMajority
