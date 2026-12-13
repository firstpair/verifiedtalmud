import VerifiedTalmud.Catalog

/-!
# Who counts and who leads the invitation to say grace?

SOURCE: Jerusalem Talmud Berakhot 7:2:6, Venice edition. Shmuel bar
Shilat either asks Rav or is himself asked. We retain both accounts.
Three ten-person groups are accepted. Venice and Schwab have seven
bread eaters and three vegetable eaters in the last group. The English
translation prints seven and two. Rabbi Avina asks about five and five.

MODELING: For this question alone, test hypothetical rules requiring
at least k bread eaters in a group of ten. This does not attribute any
cutoff or answer to a sage. It does not decide who can lead the blessing.

SOURCE: 7:2:7. Shimon ben Shetach and King Yannai discuss 300 Nazirites,
150 released from their vows and 450 offerings supplied by the king.
The subsequent meal illustrates two invitations, before and after Shimon
eats. Rabbi Yohanan reports an objection, Rabbi Jeremiah and Rabbi Abba
identify different occasions. We leave the disputed attribution of the
later teaching on grain outside the model.

MODELING: Value a resolved vow by the three offerings it saves, without
equating the sage's contribution with a cash payment. Generalize this
accounting to other group sizes only as a mathematical comparison.
Timing abstracts the two invitations without claiming a general rule
that eating suffices to lead.
-/

namespace Talmud.JerusalemPrayer
open Catalog

inductive Report
  | asksRav | isAsked
  deriving DecidableEq

def Report.involves (v : Report) (p : Person) : Prop :=
  match v with
  | .asksRav => p = «rabbi-shmuel-b-shilat» ∨ p = rav
  | .isAsked => p = «rabbi-shmuel-b-shilat»

def fits (v : Report) (p : Person) (k : Nat) : Prop :=
  v.involves p ∧ k ≤ 9 ∧ k ≤ 8 ∧ k ≤ 7

theorem compatible_thresholds (v : Report) (k : Nat) :
    fits v «rabbi-shmuel-b-shilat» k ↔ k ≤ 7 := by
  cases v <;> simp [fits, Report.involves] <;> omega

theorem transmission (p : Person) (k : Nat) :
    (∀ v, fits v p k) ↔ p = «rabbi-shmuel-b-shilat» ∧ k ≤ 7 := by
  constructor
  · intro h
    exact ⟨(h .isAsked).1, (h .isAsked).2.2.2⟩
  · rintro ⟨rfl,h⟩ v
    exact (compatible_thresholds v k).mpr h

def question (p : Person) (k : Nat) : Prop :=
  p = «rabbi-avina» ∧ k ≤ 5

theorem unresolved (v : Report) :
    ∃ a b, fits v «rabbi-shmuel-b-shilat» a ∧ fits v «rabbi-shmuel-b-shilat» b ∧
      question «rabbi-avina» a ∧ ¬ question «rabbi-avina» b := by
  exact ⟨5,6,(compatible_thresholds v _).mpr (by decide),
    (compatible_thresholds v _).mpr (by decide), ⟨rfl, by decide⟩, by simp [question]⟩

theorem negative_options (v : Report) (k : Nat) :
    (fits v «rabbi-shmuel-b-shilat» k ∧ ¬ question «rabbi-avina» k) ↔
      k = 6 ∨ k = 7 := by
  rw [compatible_thresholds]
  simp [question]
  omega

theorem forced_yes (v : Report) (bread : Nat) :
    (∀ k, fits v «rabbi-shmuel-b-shilat» k → k ≤ bread) ↔ 7 ≤ bread := by
  constructor
  · intro h
    exact h 7 ((compatible_thresholds v 7).mpr (by decide))
  · intro hb k hk
    exact Nat.le_trans ((compatible_thresholds v k).mp hk) hb

/-- The count still needing offerings is given separately from releases. -/
def contribution (p : Person) (released remaining : Nat) : Nat :=
  if p = «shimon-b-shetach» then 3 * released
  else if p = yannai then 3 * remaining else 0

theorem accounted (a b : Nat) :
    contribution «shimon-b-shetach» a b + contribution yannai a b = 3 * (a+b) := by
  simp [contribution, «shimon-b-shetach», yannai]
  omega

theorem equal_parts (a b : Nat) :
    contribution «shimon-b-shetach» a b = contribution yannai a b ↔ a = b := by
  simp [contribution, «shimon-b-shetach», yannai]
  omega

theorem exact_half_iff (n : Nat) :
    (∃ a b, a + b = n ∧ contribution «shimon-b-shetach» a b = contribution yannai a b) ↔
      n % 2 = 0 := by
  constructor
  · rintro ⟨a,b,h,he⟩
    rw [equal_parts] at he
    omega
  · intro h
    exact ⟨n/2,n/2,by omega,(equal_parts _ _).mpr rfl⟩

theorem recover_releases (a b : Nat) (total : a + b = 300)
    (sent : contribution yannai a b = 450) :
    a = 150 ∧ b = 150 ∧ contribution «shimon-b-shetach» a b = 450 := by
  simp [contribution, «shimon-b-shetach», yannai] at sent ⊢
  omega

/-- Who identifies the objection as applying at the observed invitation? -/
def disputed (reader leader : Person) (ate t : Nat) : Prop :=
  leader = «shimon-b-shetach» ∧
  ((reader = «rabbi-yirmeyah» ∧ t < ate) ∨ (reader = «rabbi-abba» ∧ ate ≤ t))

theorem opposing_occasions (ate t : Nat) :
    disputed «rabbi-yirmeyah» «shimon-b-shetach» ate t ↔
    ¬ disputed «rabbi-abba» «shimon-b-shetach» ate t := by
  simp [disputed, «rabbi-yirmeyah», «rabbi-abba»]

theorem identifies_meal (a b ate : Nat) :
    (disputed «rabbi-yirmeyah» «shimon-b-shetach» ate a ∧
     disputed «rabbi-abba» «shimon-b-shetach» ate b) ↔
      a < ate ∧ ate ≤ b := by
  simp [disputed, «rabbi-yirmeyah», «rabbi-abba»]

end Talmud.JerusalemPrayer
