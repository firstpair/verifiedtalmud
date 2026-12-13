import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Bava Kamma 7:4:1–5.
MODEL: Compare the special restitution multipliers. The final question
about produce concerns whether redemption alone triggers purchase rules.
Separate the proposed analogy from the residual-rights objection.
-/

namespace Talmud.RedemptionAnalogy
open Catalog

/-- Only the enhanced payment screen, in a case of sufficient testimony. -/
def enhanced (speaker : Person) (warranty ox : Bool) (value : Nat) : Nat :=
  if speaker = «shimon-bar-yochai» ∧ warranty then
    if ox then 5*value else 4*value
  else 0

theorem positive (w ox : Bool) (n : Nat) :
    enhanced «shimon-bar-yochai» w ox n > 2*n ↔ w = true ∧ n > 0 := by
  cases w <;> cases ox <;> simp [enhanced] <;> omega

theorem spread (w : Bool) (n : Nat) :
    enhanced «shimon-bar-yochai» w true n - enhanced «shimon-bar-yochai» w false n =
    if w then n else 0 := by
  cases w <;> simp [enhanced] <;> omega

theorem equalAwards (x y : Nat) :
    enhanced «shimon-bar-yochai» true true x = enhanced «shimon-bar-yochai» true false y ↔
    ∃ t, x = 4*t ∧ y = 5*t := by
  simp [enhanced]
  constructor
  · intro h
    exact ⟨x/4,by omega,by omega⟩
  · rintro ⟨t,rfl,rfl⟩
    omega

/-- Test a proposed bridge. A surviving redemption option may defeat
    the inference from non-sale to non-purchase. -/
def reasoning (asker respondent : Person) (option sale purchase : Prop) : Prop :=
  asker = «rebbi-justus-b-rebbi-matton» ∧ respondent = «rabbi-shimon-b-lakish» ∧
    ¬ sale ∧ (¬ option → ¬ sale → ¬ purchase)

theorem necessity (right : Prop) :
    (∀ buy : Prop, reasoning «rebbi-justus-b-rebbi-matton» «rabbi-shimon-b-lakish»
      right False buy → ¬ buy) ↔ ¬ right := by
  constructor
  · intro h hr
    exact h True ⟨rfl,rfl,id,fun n => False.elim (n hr)⟩ trivial
  · exact fun no _ h => h.2.2.2 no h.2.2.1

theorem unresolved (buy : Prop) :
    reasoning «rebbi-justus-b-rebbi-matton» «rabbi-shimon-b-lakish» True False buy := by
  exact ⟨rfl,rfl,id,fun h => False.elim (h trivial)⟩

/-- For the proposed Sabbath sale consider liability for detaching
    alone and the proposed association with a sale. -/
def transaction (speaker : Person) (sold detached : Bool) : Prop :=
  speaker = «rabbi-yannai-b-yishmael» ∧ sold = true ∧ detached = true

def ground (speaker : Person) (detached : Bool) : Prop :=
  speaker = «rebbi-yose-b-rebbu-abun» ∧ detached = true

theorem coexistence (s d : Bool) (h : transaction «rabbi-yannai-b-yishmael» s d) :
    ground «rebbi-yose-b-rebbu-abun» d ∧
    ¬ (∀ d', s = true → ground «rebbi-yose-b-rebbu-abun» d') := by
  refine ⟨⟨rfl,h.2.2⟩,fun all => ?_⟩
  exact Bool.false_ne_true (all false h.2.1).2

end Talmud.RedemptionAnalogy
