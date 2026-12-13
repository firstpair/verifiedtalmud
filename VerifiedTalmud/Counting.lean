import VerifiedTalmud.Catalog

/-!
Niddah 64a:1–8 counts observations in a run advancing by one day of
the month at a time. Only the status of this pattern is modeled.
No calendar feasibility, practical advice or medical inference is intended.
A prior fixed day, if applicable, is included as the first observation.
-/
namespace Talmud.Counting
open Catalog

def advances : List Nat → Prop
  | [] | [_] => True
  | d :: e :: rest => e = d + 1 ∧ advances (e :: rest)

def establishes (authority : Person) (prior : Bool) (dates : List Nat) : Prop :=
  advances dates ∧ (authority = rav ∨ authority = «shmuel-(amora)») ∧
    3 ≤ (if authority = rav ∧ prior = false then dates.length else dates.length - 1)

theorem divergence (dates : List Nat) (prior : Bool) :
    (establishes rav prior dates ∧ ¬ establishes «shmuel-(amora)» prior dates) ↔
    advances dates ∧ prior = false ∧ dates.length = 3 := by
  cases prior <;> simp [establishes, show «shmuel-(amora)» ≠ rav by decide] <;> grind

theorem shmuel_implies_rav (dates : List Nat) (prior : Bool)
    (h : establishes «shmuel-(amora)» prior dates) : establishes rav prior dates := by
  cases prior <;> simp [establishes, show «shmuel-(amora)» ≠ rav by decide] at * <;> grind

theorem prior_agreement (dates : List Nat) :
    establishes rav true dates ↔ establishes «shmuel-(amora)» true dates := by
  simp [establishes]

theorem first_three (d : Nat) :
    establishes rav false [d,d+1,d+2] ∧ ¬ establishes «shmuel-(amora)» false [d,d+1,d+2] := by
  rw [divergence]
  simp [advances]

theorem fixed_fifteenth :
    ¬ establishes rav true [15,16,17] ∧ establishes rav true [15,16,17,18] := by
  simp [establishes, advances]

theorem implicit_twentieth :
    ¬ establishes «shmuel-(amora)» false [21,22,23] ∧
    establishes «shmuel-(amora)» true [20,21,22,23] ∧
    ¬ establishes «shmuel-(amora)» true [20,21,22,24] := by
  simp [establishes, advances, show «shmuel-(amora)» ≠ rav by decide]

/- Keritot 8a:15–17. Each case is a group of five of the same kind.
   The report of Rabban Shimon is contrasted with the opening rule.
   His ruling here refers to the definite case only. -/
structure Account where
  now : Nat
  later : Nat
  deriving DecidableEq

def bill (definite : Bool) : Account := ⟨1, if definite then 4 else 0⟩
def court (speaker : Person) : Option Account :=
  if speaker = «rabban-shimon-b-gamliel» then some ⟨1,0⟩ else none

def total (a : Account) := a.now + a.later

theorem same_immediate :
    (court «rabban-shimon-b-gamliel»).map Account.now = some (bill true).now ∧
    (court «rabban-shimon-b-gamliel»).map Account.later ≠ some (bill true).later := by decide

theorem equals_uncertain (definite : Bool) :
    court «rabban-shimon-b-gamliel» = some (bill definite) ↔ definite = false := by
  cases definite <;> decide

theorem obligation_difference (n : Nat) (a : Account)
    (h : court «rabban-shimon-b-gamliel» = some a) :
    n * total (bill true) = n * total a + 4 * n := by
  simp [court] at h
  subst a
  change n * 5 = n * 1 + 4 * n
  omega

theorem mixed_account :
    (bill true).now + (bill false).now = 2 ∧
    total (bill true) + total (bill false) = 6 := by decide

/- Prices in quarter silver dinars. Leave the gold conversion explicit. -/
theorem expenditure (a : Account) (h : court «rabban-shimon-b-gamliel» = some a)
    (silverPerGold : Nat) :
    total (bill true) * (4 * silverPerGold) = (20 * silverPerGold) * total a := by
  simp [court] at h
  subst a
  change 5 * (4 * silverPerGold) = (20 * silverPerGold) * 1
  omega
end Talmud.Counting
