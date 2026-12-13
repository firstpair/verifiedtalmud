import VerifiedTalmud.Catalog

namespace Talmud.TitheCoins
open Catalog
set_option autoImplicit false

/-! SOURCE: Jerusalem Talmud Maaser Sheni 2:3:1–2.
Equal denominations. The conditional declaration required by
Rabbi Zeira is assumed made. Keep proportions exact by cross multiplication. -/
def secured (p : Person) (due held : Nat) : Nat :=
  if p = «rav-zera» then min due held else 0

theorem loss_minimal (due held n : Nat) :
    n ≤ secured «rav-zera» due held ↔ n ≤ due ∧ n ≤ held := by
  simp [secured]
  omega

theorem repeated_collection (due a b : Nat) :
    secured «rav-zera» due a +
      secured «rav-zera» (due - secured «rav-zera» due a) b =
      secured «rav-zera» due (a+b) := by
  simp [secured]
  omega

def line (p : Person) (due total held n : Nat) : Prop :=
  p = «rabbi-yonah» ∧ n * total = due * held

theorem priority_dominates (due total held n : Nat)
    (h : line «rabbi-yonah» due total held n)
    (size : 0 < total) (d : due ≤ total) (c : held ≤ total) :
    n ≤ secured «rav-zera» due held := by
  rw [loss_minimal]
  constructor
  · apply Nat.le_of_mul_le_mul_right _ size
    rw [h.2]
    exact Nat.mul_le_mul_left _ c
  · apply Nat.le_of_mul_le_mul_right _ size
    rw [h.2, Nat.mul_comm held total]
    exact Nat.mul_le_mul_right _ d

theorem priority_strict (due total held n : Nat)
    (h : line «rabbi-yonah» due total held n)
    (d : 0 < due) (mixed : due < total) (c : 0 < held) (incomplete : held < total) :
    n < secured «rav-zera» due held := by
  have ltMin : n < secured «rav-zera» due held ↔ n < due ∧ n < held := by
    simp [secured]
    omega
  rw [ltMin]
  constructor
  · apply Nat.lt_of_mul_lt_mul_right (a := total)
    rw [h.2]
    exact Nat.mul_lt_mul_of_pos_left incomplete d
  · apply Nat.lt_of_mul_lt_mul_right (a := total)
    rw [h.2, Nat.mul_comm held total]
    exact Nat.mul_lt_mul_of_pos_right mixed c

/-! DISPUTE: 2:4:1–3. For a mixed exchange assume a positive amount of
silver and enough total for a valid exchange. Units are half-denars
in the examples. The common threshold is a parameter in the general test. -/
def exchange (interpreter : Person) (opinion : Option Person) (coin fruit : Nat) : Prop :=
  interpreter = «rabbi-shimon-b-lakish» ∧ opinion = none ∧ 0 < fruit ∧ fruit < coin

theorem disagreement (coin fruit : Nat) :
    (exchange «rabbi-shimon-b-lakish» none coin fruit ∧
     ¬ exchange «rabbi-shimon-b-lakish» (some «rabbi-meir») coin fruit) ↔
    1 ≤ fruit ∧ fruit + 1 ≤ coin := by
  simp [exchange]
  omega

theorem ratio_fails :
    ¬ ∃ rule : Nat → Nat → Prop,
      (∀ a b, rule a b ↔ rule (a+a) (b+b)) ∧
      (∀ a b, 0 < a → 0 < b → 2 ≤ a+b →
        (rule a b ↔ exchange «rabbi-shimon-b-lakish» none 2 b)) := by
  rintro ⟨rule,scale,test⟩
  have one := test 1 1 (by decide) (by decide) (by decide)
  have two := test 2 2 (by decide) (by decide) (by decide)
  simp [exchange] at one two
  exact two ((scale 1 1).mp one)

/-- The two disputants' Jerusalem split in denars. The other silver
and small-change allocations are the Houses' proposals. -/
def disputant (p : Person) : Prop := p = «shimon-b-azzai» ∨ p = «shimon-b-zoma»

def allocation (p : Person) (pieces silver change : Nat) : Prop :=
  disputant p ∧ silver = 3*pieces ∧ change = pieces

theorem reconstruct (p : Person) (n silver change : Nat)
    (h : allocation p n silver change) :
    (p = «shimon-b-azzai» ∨ p = «shimon-b-zoma») ∧
    silver + change = 4*n ∧ silver = 3*change ∧
    (0 < n → change < 2*n ∧ 2*n < silver) := by
  refine ⟨h.1, ?_⟩
  obtain ⟨_,s,c⟩ := h
  omega

theorem cannot_blend_houses (n a b silver change : Nat) (positive : 0 < n)
    (same : a+b = n) (shammai_hillel : change = 4*a + 2*b) :
    ¬ allocation «shimon-b-azzai» n silver change ∧
    ¬ allocation «shimon-b-zoma» n silver change := by
  have diff : change ≠ n := by omega
  exact ⟨fun h => diff h.2.2, fun h => diff h.2.2⟩

/-! SOURCE: 4:5:1,4. Distinguish variant attributions of the
eleven/ten split. Compare only the integer counts for one issar. -/
inductive Account where
  | ten | split | eleven (source : Person)

def value (a : Account) (certain doubtful : Nat) : Nat :=
  match a with
  | .ten => 10*(certain + doubtful)
  | .split => 11*certain + 10*doubtful
  | .eleven p => if p = «bar-kappara»
                   then 11*(certain + doubtful) else 0

theorem policy_gaps (c d : Nat) :
    value .ten c d + c = value .split c d ∧
    value .split c d + d =
      value (.eleven «bar-kappara») c d := by
  simp [value]
  omega

theorem recover_mix (a b c d : Nat)
    (high : value (.eleven «bar-kappara») a b =
      value (.eleven «bar-kappara») c d)
    (middle : value .split a b = value .split c d) : a = c ∧ b = d := by
  simp [value] at high middle
  omega

end Talmud.TitheCoins
