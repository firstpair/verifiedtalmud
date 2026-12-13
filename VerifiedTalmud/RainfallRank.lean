import VerifiedTalmud.Catalog

namespace Talmud.RainfallRank
open Catalog
set_option autoImplicit false

/-! The displayed order alone. The alternative transmission does
not specify the permutation. No astronomy is inferred. -/
inductive Account where | early | middle | late
inductive Rank where | first | second | third
  deriving DecidableEq

def speaker : Account → Person
  | .early => «rabbi-meir»
  | .middle => «rabbi-yehudah-b-ilai»
  | .late => «rabbi-yose-b-chalafta»

def day : Account → Rank → Nat
  | .early,.first => 3
  | .early,.second | .middle,.first => 7
  | .late,.third => 30
  | .late,.second | .middle,.third => 23
  | _,_ => 17

theorem common (d : Nat) :
    (∀ a, ∃ r, day a r = d) ↔ d = 17 := by
  constructor
  · intro k
    obtain ⟨i,x⟩ := k .early
    obtain ⟨j,y⟩ := k .late
    cases i <;> cases j <;> simp [day] at * <;> omega
  · rintro rfl a
    cases a
    · exact ⟨.third,rfl⟩
    · exact ⟨.second,rfl⟩
    · exact ⟨.first,rfl⟩

theorem ranked (a : Account) (r : Rank) (h : day a r = 17) :
    (r = .first ↔ speaker a = «rabbi-yose-b-chalafta») ∧
    (r = .second ↔ speaker a = «rabbi-yehudah-b-ilai») ∧
    (r = .third ↔ speaker a = «rabbi-meir») := by
  cases a <;> cases r <;> first | contradiction | decide

theorem earliest (a : Account) :
    day a .first = 3 ↔ speaker a = «rabbi-meir» := by
  cases a <;> decide

theorem variant (alternative : Account → Person) :
    (∀ a, day a .first = 3 → alternative a = «rabbi-meir») ↔
    alternative .early = «rabbi-meir» := by
  constructor
  · exact fun h => h .early rfl
  · intro k a h
    cases a <;> first | contradiction | exact k

def depth : Rank → Nat
  | .first => 1
  | .second => 2
  | .third => 3

theorem differing_depth (r : Rank) (n : Nat) :
    depth r ≤ n ∧ ¬3 ≤ n ↔
    (n = 1 ∧ r = .first) ∨ (n = 2 ∧ r ≠ .third) := by
  cases r <;> simp [depth] <;> omega

end Talmud.RainfallRank
