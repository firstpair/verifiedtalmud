import VerifiedTalmud.Catalog

/-!
SOURCE: Moed Katan 21b:18–19, 22a:3–6,11–12.
MODEL: One-based days. Compare ordinary arrivals with household head
present, other requirements satisfied. Keep the cemetery case distinct.
On day seven test two completions of the open question at 22a:6.
-/

namespace Talmud.SharedMourning
open Catalog

def joins (reader : Person) (near : Bool) (day : Nat) : Prop :=
  near = true ∧ 1 ≤ day ∧
  (((reader = «rav-chisda» ∨ reader = «rabbi-yochanan-b-napacha» ∨
     reader = «shimon-bar-yochai») ∧ day ≤ 7) ∨
    (reader = «rav-nachman-b-yaakov» ∧ day ≤ 3))

theorem addedWindow (n : Bool) (d : Nat) :
    (joins «shimon-bar-yochai» n d ∧ ¬ (n = true ∧ 1 ≤ d ∧ d ≤ 3)) ↔
    n = true ∧ 4 ≤ d ∧ d ≤ 7 := by
  simp [joins, «shimon-bar-yochai», «rav-nachman-b-yaakov»]
  grind

theorem sameCount (n : Bool) (d : Nat) :
    joins «rav-chisda» n d ↔ joins «rabbi-yochanan-b-napacha» n d := by
  simp [joins, «rav-chisda», «rabbi-yochanan-b-napacha», «rav-nachman-b-yaakov»]

theorem properInclusion :
    (∀ n d, joins «rav-nachman-b-yaakov» n d → joins «rav-chisda» n d) ∧
    (∃ n d, joins «rav-chisda» n d ∧ ¬ joins «rav-nachman-b-yaakov» n d) := by
  constructor
  · intro n d
    simp [joins, «rav-chisda», «rabbi-yochanan-b-napacha», «shimon-bar-yochai»,
      «rav-nachman-b-yaakov»]
    grind
  · exact ⟨true,4,by unfold joins; decide⟩

/-- In the last-day case preserve the chain of transmission. -/
inductive Visitors | seated | stirring | gone

def lastDay (reporter via teacher : Person) (includeStirring : Bool) (v : Visitors) : Prop :=
  reporter = «rabbi-hiyya-b-gamda» ∧ via = «rebbi-yossi-b-shaul» ∧ teacher = «rabi» ∧
  (v = .seated ∨ (v = .stirring ∧ includeStirring = true))

theorem guaranteed (v : Visitors) :
    (∀ b, lastDay «rabbi-hiyya-b-gamda» «rebbi-yossi-b-shaul» «rabi» b v) ↔
    v = .seated := by
  cases v <;> simp [lastDay]

theorem impossible (v : Visitors) :
    (¬ ∃ b, lastDay «rabbi-hiyya-b-gamda» «rebbi-yossi-b-shaul» «rabi» b v) ↔
    v = .gone := by
  cases v <;> simp [lastDay]

def disputed (asker reporter via teacher : Person) (v : Visitors) : Prop :=
  asker = «rav-anan» ∧ lastDay reporter via teacher true v ∧
    ¬ lastDay reporter via teacher false v

theorem unresolved (v : Visitors) :
    disputed «rav-anan» «rabbi-hiyya-b-gamda» «rebbi-yossi-b-shaul» «rabi» v ↔
      v = .stirring := by
  cases v <;> simp [disputed,lastDay]

/-- Compare an inclusive last day of seven with seven days started on
    learning the news at arrival. -/
theorem savedTime (d : Nat) (h : joins «shimon-bar-yochai» true d) :
    d + 6 - 7 = d - 1 ∧ d + 6 - 7 ≤ 6 ∧ (d + 6 - 7 = 6 ↔ d = 7) := by
  unfold joins at h
  omega

def starts (speaker : Person) (turn day : Nat) : Prop :=
  speaker = «rava» ∧ turn ≤ day ∧ day < turn + 7

theorem gateOnlyDays (turn burial day : Nat) (h : turn ≤ burial) :
    (starts «rava» turn day ∧ ¬ (burial ≤ day ∧ day < burial + 7)) ↔
    turn ≤ day ∧ day < min burial (turn + 7) := by
  simp [starts]
  omega

theorem commonDay (turn burial : Nat) (h : turn ≤ burial) :
    (∃ d, starts «rava» turn d ∧ burial ≤ d ∧ d < burial + 7) ↔
    burial - turn < 7 := by
  constructor
  · rintro ⟨d,⟨_,_,_⟩,_,_⟩
    omega
  · intro e
    exact ⟨burial,⟨rfl,h,by omega⟩,by omega,by omega⟩

end Talmud.SharedMourning
