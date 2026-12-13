import VerifiedTalmud.Catalog

/-!
# Meal allowances and deposits in Jerusalem Shabbat and Eruvin

SOURCE: Jerusalem Talmud Shabbat 16:3:1–3 (Venice). In the ordinary
Sabbath case the anonymous allowance falls from three meals to two
to one. Rabbi Yose keeps three. A baraita then compares the portion
size for saving food with the portion size for an eruv.

MODELING: Model one person and a fixed portion per meal. Use the three
listed times and exclude the separate Yom Kippur case. For the child
or sick person take personal need to be at most the standard amount,
and for the large eater take it to be at least that much. The max and
min functions encode only these comparisons. No safety guidance follows.

SOURCE: Jerusalem Talmud Eruvin 8:2:1–3 (Venice). Two meals per person
for a travel eruv. Rabbi Meir and Rabbi Yehuda describe different bread
consumption patterns. Later the discussion compares twelve and eight
egg volumes per loaf. Rav Huna deducts a third for expenses.

MODELING: Follow Guggenheimer's reading of the deduction on the first
loaf. Distinguish the whole loaf from Rabbi Shimon's two-thirds share.
Use thirds of an egg volume for exact arithmetic. The identification of
unqualified Rabbi Shimon with Shimon bar Yohai is conventional. The
calculation concerns these specified measures only.
-/

namespace Talmud.SabbathLimits
open Catalog

inductive Time where
  | night | morning | afternoon
  deriving DecidableEq

def remaining : Time → Nat
  | .night => 3
  | .morning => 2
  | .afternoon => 1

def within (t : Time) (portion amount : Nat) : Prop :=
  amount ≤ remaining t * portion

def allowance (teacher : Person) (portion amount : Nat) : Prop :=
  teacher = «rabbi-yose-b-chalafta» ∧ amount ≤ 3 * portion

theorem extra_allowed (t : Time) (p n : Nat) :
    (allowance «rabbi-yose-b-chalafta» p n ∧ ¬ within t p n) ↔
      remaining t * p < n ∧ n ≤ 3 * p := by
  simp [allowance, within, and_comm]

theorem difference_possible (t : Time) (p : Nat) :
    (∃ n, allowance «rabbi-yose-b-chalafta» p n ∧ ¬ within t p n) ↔
    t ≠ .night ∧ 0 < p := by
  simp only [extra_allowed]
  cases t <;> simp [remaining] <;> constructor
  all_goals
    first
    | rintro ⟨n, h, k⟩; omega
    | intro h; exact ⟨3 * p, by omega⟩
    | omega

theorem across_all_times (p n : Nat) :
    (∀ t, within t p n) ↔ n ≤ p := by
  constructor
  · intro h
    simpa [within, remaining] using h .afternoon
  · intro h t
    cases t <;> simp [within, remaining] <;> omega

def saved (personal standard : Nat) := max personal standard
def deposited (personal standard : Nat) := min personal standard

theorem portions_balance (p a : Nat) :
    saved p a + deposited p a = p + a ∧
    (deposited p a = saved p a ↔ p = a) := by
  unfold saved deposited
  omega

/-- Compare the two-meal deposit with the amount for one afternoon meal. -/
theorem afternoon_covers (p a : Nat) :
    within .afternoon (saved p a) (2 * deposited p a) ↔
    2 * p ≤ a ∨ 2 * a ≤ p := by
  simp [within, remaining, saved, deposited]
  omega

theorem full_deposit (p a : Nat) :
    allowance «rabbi-yose-b-chalafta» (saved p a) (2 * deposited p a) ∧
    within .morning (saved p a) (2 * deposited p a) := by
  simp [allowance, within, remaining, saved, deposited]
  omega

/-- The variables are amounts of bread per meal under a single profile. -/
def meets (teacher : Person) (weekday sabbath supplied : Nat) : Prop :=
  (teacher = «rabbi-meir» ∧ 2 * weekday ≤ supplied) ∨
  (teacher = «rabbi-yehudah-b-ilai» ∧ 2 * sabbath ≤ supplied)

theorem weekday_advantage (w s : Nat) :
    (∃ n, meets «rabbi-meir» w s n ∧ ¬ meets «rabbi-yehudah-b-ilai» w s n) ↔
    w < s := by
  simp [meets, «rabbi-meir», «rabbi-yehudah-b-ilai»]
  constructor
  · rintro ⟨n, h, k⟩
    omega
  · intro h
    exact ⟨2 * w, by omega⟩

theorem sabbath_advantage (w s : Nat) :
    (∃ n, meets «rabbi-yehudah-b-ilai» w s n ∧ ¬ meets «rabbi-meir» w s n) ↔
    s < w := by
  simp [meets, «rabbi-meir», «rabbi-yehudah-b-ilai»]
  constructor
  · rintro ⟨n, h, k⟩
    omega
  · intro h
    exact ⟨2 * s, by omega⟩

theorem same_test (w s : Nat) :
    (∀ n, meets «rabbi-meir» w s n ↔ meets «rabbi-yehudah-b-ilai» w s n) ↔
    w = s := by
  simp [meets, «rabbi-meir», «rabbi-yehudah-b-ilai»]
  constructor
  · intro h
    have := h (2 * w)
    have := h (2 * s)
    omega
  · rintro rfl
    simp

def netLoaf (authority : Person) (gross net : Nat) : Prop :=
  authority = «rav-huna» ∧ 3 * net = 2 * gross

def loafTest (teacher : Person) (loaf supplied : Nat) : Prop :=
  (teacher = «rabbi-yohanan-b-berokah» ∧ loaf ≤ supplied) ∨
  (teacher = «shimon-bar-yochai» ∧ 2 * loaf ≤ 3 * supplied)

theorem after_expenses (net : Nat) (h : netLoaf «rav-huna» 36 net) :
    net = 24 ∧ net < 36 := by
  unfold netLoaf at h
  omega

theorem equal_loaves (loaf n : Nat) :
    (loafTest «shimon-bar-yochai» loaf n ∧ ¬ loafTest «rabbi-yohanan-b-berokah» loaf n) ↔
      2 * loaf ≤ 3 * n ∧ n < loaf := by
  simp [loafTest, «shimon-bar-yochai», «rabbi-yohanan-b-berokah»]

theorem deposit_gap (net n : Nat) (h : netLoaf «rav-huna» 36 net) :
    (loafTest «shimon-bar-yochai» 24 n ∧ ¬ loafTest «rabbi-yohanan-b-berokah» net n) ↔
    16 ≤ n ∧ n < 24 := by
  rw [(after_expenses net h).1, equal_loaves]
  omega

end Talmud.SabbathLimits
