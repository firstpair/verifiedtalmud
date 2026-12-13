import VerifiedTalmud.Catalog

namespace Talmud.UncertainWeek
open Catalog
set_option autoImplicit false

/-! SOURCE: Jerusalem Talmud Shabbat 7:1:5. An adult has lost the
weekday. Use days 1, 2, ... and weekday residues modulo seven.
An observance is a designated day, not a claim about permitted work.
DISPUTE: Rav and Samuel are an unordered pair in the witness. -/

inductive Start where | countFirst | restFirst
  deriving DecidableEq

def pair (a b : Person) : Prop :=
  (a = «rav» ∧ b = «shmuel-(amora)») ∨ (a = «shmuel-(amora)» ∧ b = «rav»)

def fixedDay (s : Start) (n : Nat) : Nat :=
  match s with
  | .countFirst => 7 * n + 7
  | .restFirst => 7 * n + 1

def scheduled (a b : Person) (s : Start) (d : Nat) : Prop :=
  pair a b ∧ ∃ n, fixedDay s n = d

theorem disjoint (d : Nat) :
    ¬ (scheduled «rav» «shmuel-(amora)» .countFirst d ∧
      scheduled «rav» «shmuel-(amora)» .restFirst d) := by
  rintro ⟨⟨_,n,hn⟩,_,m,hm⟩
  simp [fixedDay] at hn hm
  omega

theorem one_in_seven (s : Start) (d : Nat) (pos : 1 ≤ d) :
    scheduled «rav» «shmuel-(amora)» s d ↔ d % 7 = fixedDay s 0 % 7 := by
  constructor
  · rintro ⟨_,n,rfl⟩
    cases s <;> simp [fixedDay] <;> omega
  · intro h
    refine ⟨Or.inl ⟨rfl,rfl⟩,?_⟩
    cases s
    · exact ⟨d / 7 - 1,by simp [fixedDay] at *; omega⟩
    · exact ⟨d / 7,by simp [fixedDay] at *; omega⟩

theorem fixed_cannot_correct (s : Start) (d e : Nat)
    (x : scheduled «rav» «shmuel-(amora)» s d)
    (y : scheduled «rav» «shmuel-(amora)» s e) (trueRest : Fin 7) :
    d % 7 = trueRest.val ↔ e % 7 = trueRest.val := by
  obtain ⟨_,n,rfl⟩ := x
  obtain ⟨_,m,rfl⟩ := y
  cases s <;> simp [fixedDay] <;> omega

/-- Rav Naḥman bar Jacob's six stated waits, each followed by a day
of observance. Compute the day numbers as cumulative sums. -/
def marks := [7, 7+6, 7+6+5, 7+6+5+4, 7+6+5+4+3, 7+6+5+4+3+2]

def hit (p : Person) (elapsed : Nat) (phase : Fin 7) : Prop :=
  p = «rav-nachman-b-yaakov» ∧ ∃ d ∈ marks, (elapsed + d) % 7 = phase.val

theorem first_round (w : Fin 7) :
    hit «rav-nachman-b-yaakov» 0 w ↔
    w.val = 0 ∨ w.val = 1 ∨ w.val = 4 ∨ w.val = 6 := by
  simp [hit,marks]
  omega

theorem surpasses_fixed (s : Start) (w : Fin 7)
    (h : ∃ d, scheduled «rav» «shmuel-(amora)» s d ∧ d % 7 = w.val) :
    hit «rav-nachman-b-yaakov» 0 w := by
  obtain ⟨_,⟨_,n,rfl⟩,e⟩ := h
  rw [first_round]
  cases s <;> simp [fixedDay] at e <;> omega

theorem misses_despite_six (start : Nat) :
    ∃ w : Fin 7, ¬ hit «rav-nachman-b-yaakov» start w := by
  refine ⟨⟨(start + 2) % 7,by omega⟩,?_⟩
  simp [hit,marks]
  omega

/-- MODELING: immediately restart the list after day 27. The text's
difficult lines after the list are not used to establish this convention. -/
def two (p : Person) (w : Fin 7) := hit p 0 w ∨ hit p 27 w

theorem two_rounds (w : Fin 7) :
    two «rav-nachman-b-yaakov» w ↔ w.val ≠ 2 := by
  have range := w.isLt
  unfold two
  rw [first_round]
  simp [hit,marks]
  omega

theorem third_round (w : Fin 7) :
    two «rav-nachman-b-yaakov» w ∨ hit «rav-nachman-b-yaakov» 54 w := by
  rw [two_rounds]
  simp [hit,marks]
  omega

theorem earliest_guarantee (n : Nat) :
    (∀ w : Fin 7, two «rav-nachman-b-yaakov» w ∨
      ∃ d ∈ marks, d ≤ n ∧ (54 + d) % 7 = w.val) ↔ 18 ≤ n := by
  constructor
  · intro h
    have witness := h ⟨2,by decide⟩
    rw [two_rounds] at witness
    simp [marks] at witness
    omega
  · intro h w
    rw [two_rounds]
    by_cases eq : w.val = 2
    · exact Or.inr ⟨18,by decide,h,by omega⟩
    · exact Or.inl eq

theorem seven_round_reset (start : Nat) (w : Fin 7) :
    hit «rav-nachman-b-yaakov» (start + 7*27) w ↔ hit «rav-nachman-b-yaakov» start w := by
  unfold hit
  apply and_congr_right
  intro _
  apply exists_congr
  intro d
  rw [Nat.add_right_comm start (7*27) d, Nat.add_mod (start + d) (7*27) 7]
  simp

end Talmud.UncertainWeek
