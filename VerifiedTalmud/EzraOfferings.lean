import VerifiedTalmud.Catalog

/-!
SOURCE: Horayot 6a:2–3,8–10 and 6b:1–5.
MODEL: The three proposed accounts of twelve are tested as arithmetic
possibilities. Restrict Rabbi Yehuda to the examples actually proposed.
Exceptional circumstances at 6a:10 preclude inferring general liability.
-/

namespace Talmud.EzraOfferings
open Catalog

/-- Count tribal and court contributions separately. -/
def account (teacher : Person) (affected occasions tribes court : Nat) : Prop :=
  (teacher = «rabbi-yehudah-b-ilai» ∧ (affected = 7 ∨ affected = 12) ∧
    occasions = 1 ∧ tribes = 12 ∧ court = 0) ∨
  (teacher = «shimon-bar-yochai» ∧ affected ≤ 12 ∧ occasions = 1 ∧
    tribes = affected ∧ court = 1) ∨
  (teacher = «rabbi-meir» ∧ tribes = 0 ∧ court = occasions)

theorem twelveWays :
    account «rabbi-yehudah-b-ilai» 7 1 12 0 ∧
    account «rabbi-yehudah-b-ilai» 12 1 12 0 ∧
    account «shimon-bar-yochai» 11 1 11 1 ∧ account «rabbi-meir» 12 12 0 12 := by
  unfold account
  decide

theorem courtRemainder (n k t c : Nat) (h : account «shimon-bar-yochai» n k t c) :
    t+c = 12 ↔ n = 11 := by
  simp [account, «rabbi-meir», «shimon-bar-yochai», «rabbi-yehudah-b-ilai»] at h
  omega

theorem repeatedActs (n k t c : Nat) (h : account «rabbi-meir» n k t c) :
    t+c = 12 ↔ k = 12 := by
  simp [account, «rabbi-meir», «shimon-bar-yochai», «rabbi-yehudah-b-ilai»] at h
  omega

theorem drawnAlong (n k t c : Nat) (h : account «rabbi-yehudah-b-ilai» n k t c) :
    (t-n = 5 ∨ t-n = 0) ∧ (t > n ↔ n = 7) := by
  simp [account, «rabbi-meir», «shimon-bar-yochai», «rabbi-yehudah-b-ilai»] at h
  omega

theorem noEqualDistribution : (∃ n : Nat, 12*n = 96) ∧
    ¬ ∃ n : Nat, 12*n = 77 := by
  exact ⟨⟨8,rfl⟩,fun ⟨n,h⟩ => by omega⟩

/-- A possible inference from the sounds in Ezra 3:13 requires
    a link between audibility and the numbers of participants. -/
theorem equalSoundInsufficient (n : Nat) (hn : 0 < n) :
    ∃ old young : Nat, old < young ∧ 2*old = young := by
  exact ⟨n,2*n,by omega,rfl⟩

/-- Counting Ephraim apart from the other branch of Joseph adds one.
    Hold the proposed exclusion of Levi fixed. -/
abbrev separate (reader branch parent : Person) (inheritance : Bool) : Prop :=
  branch = «ephraim» ∧ parent = «joseph» ∧
  (reader = «abaye» ∨ (reader = «rava» ∧ inheritance = true))

def total (reader branch parent : Person) (inheritance : Bool) : Nat :=
  if separate reader branch parent inheritance then 12 else 11

theorem restoreTwelve (i : Bool) :
    (total «abaye» «ephraim» «joseph» i = total «rava» «ephraim» «joseph» i) ↔
    i = true := by
  cases i <;> decide

theorem addedBody (priest extra : Nat) :
    11 + priest + extra = 12 ↔
    (priest = 1 ∧ extra = 0) ∨ (priest = 0 ∧ extra = 1) := by
  omega

/-- As a counterexample, ceremonial recognition need not imply that
    Ephraim counts separately in the court context. -/
def honor (honorific inheritance : Bool) : Prop :=
  honorific = true ∨ separate «rava» «ephraim» «joseph» inheritance

theorem honorDoesNotDecide :
    ¬ (∀ i, honor true i → separate «rava» «ephraim» «joseph» i) ∧
    (∀ i, honor false i → separate «rava» «ephraim» «joseph» i) := by
  unfold honor
  decide

end Talmud.EzraOfferings
