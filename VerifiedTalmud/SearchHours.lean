import VerifiedTalmud.Catalog

namespace Talmud.SearchHours
open Catalog
set_option autoImplicit false

/-! SOURCE: Jerusalem Talmud Pesachim 1:3–5. Hours are numbered
from one. Model public instructions through the beginning of six,
not the separate question of the biblical source of the prohibition. -/

/-- 1:3:1–3. One reading of the three times as actual checks.
The number alone does not distinguish times. -/
def count (reporter authority : Person) (night morning removal : Nat) : Prop :=
  reporter = «rabbi-yochanan-b-napacha» ∧ authority = «rabbi-yehudah-b-ilai» ∧
    night + morning + removal = 3

theorem one_each (n m r : Nat)
    (h : count «rabbi-yochanan-b-napacha» «rabbi-yehudah-b-ilai» n m r) :
    (0 < n ∧ 0 < m ∧ 0 < r) ↔ n = 1 ∧ m = 1 ∧ r = 1 := by
  obtain ⟨_,_,e⟩ := h
  omega

inductive Action where
  | eat | hold | burn
  deriving DecidableEq

def timing (p : Person) (heave : Bool) (hour : Nat) : Action :=
  if 6 ≤ hour then .burn
  else if hour ≤ 4 ∨ p = «rabbi-meir» ∨ (p = «rabban-gamliel» ∧ heave) then .eat
  else .hold

theorem sole_dispute (h : Nat) (valid : 1 ≤ h ∧ h ≤ 6) :
    timing «rabbi-meir» false h ≠ timing «rabbi-yehudah-b-ilai» false h ↔ h = 5 := by
  simp [timing,«rabbi-meir»,«rabbi-yehudah-b-ilai»]
  split <;> simp <;> omega

/-- 1:4:4. An integer-hour model of the stated risk of confusing
an earlier hour with the seventh. No assumption about clock precision. -/
def margin (p : Person) : Nat := if p = «rabbi-meir» then 1 else 2

theorem confusion (p : Person) (named : p = «rabbi-meir» ∨ p = «rabbi-yehudah-b-ilai»)
    (h : Nat) (valid : 1 ≤ h ∧ h ≤ 6) :
    timing p false h = .eat ↔ h + margin p < 7 := by
  rcases named with rfl | rfl <;>
    simp [timing,margin,«rabbi-meir»,«rabbi-yehudah-b-ilai»] <;>
    first | omega | split <;> simp <;> omega

/-- 1:5:1. Remaining loaves are counted after the indicated removal. -/
def loaves (p : Person) (n : Nat) : Action :=
  if p = «rabbi-yehudah-b-ilai» then
    match n with
    | 0 => .burn | 1 => .hold | _ => .eat
  else .hold

theorem count_decodes (n h : Nat) (bounds : n ≤ 2 ∧ 1 ≤ h ∧ h ≤ 6) :
    loaves «rabbi-yehudah-b-ilai» n = timing «rabbi-yehudah-b-ilai» false h ↔
    (n = 2 ∧ h ≤ 4) ∨ (n = 1 ∧ h = 5) ∨ (n = 0 ∧ h = 6) := by
  have ns : n = 0 ∨ n = 1 ∨ n = 2 := by omega
  rcases ns with rfl|rfl|rfl <;> simp [loaves,timing,«rabbi-meir»,«rabbi-yehudah-b-ilai»] <;>
    split <;> simp <;> omega

theorem presence_insufficient :
    ¬ ∃ decode : Prop → Action, ∀ n, n ≤ 2 →
      loaves «rabbi-yehudah-b-ilai» n = decode (0 < n) := by
  rintro ⟨f,h⟩
  have one := h 1 (by decide)
  have two := h 2 (by decide)
  simp [loaves] at one two
  exact absurd (one.trans two.symm) (by decide)

/-- 1:5:5. Two proposed explanations of the extra eating hour.
A test of thanksgiving loaves uses the version in which they are fit. -/
inductive Reason where
  | sanctity | fewEaters
  deriving DecidableEq

inductive Food where
  | heave | thanksgiving

def extra (r : Reason) (food : Food) : Prop :=
  r = .sanctity ∨ food = .heave

def explains (p : Person) (food : Food) (r : Reason) : Prop :=
  ((p = «rabban-gamliel» ∧ food = .heave) ∨
   (p = «rabbi-natan-habavli» ∧ food = .thanksgiving)) ∧ extra r food

theorem loaf_discriminates (r : Reason) :
    explains «rabban-gamliel» .heave r ∧
    (explains «rabbi-natan-habavli» .thanksgiving r ↔ r = .sanctity) := by
  cases r <;> simp [explains,extra]

/-- 1:5:6. The resemblance is a match by food category.
Two attestations differ in force. -/
def resembles (authority candidate : Person) : Prop :=
  (authority = «rabbi-yehudah-b-pazi» ∨ authority = «rabbi-shimon-b-yehotsadak») ∧
  (∀ h, 1 ≤ h → h ≤ 6 → timing candidate false h = timing «rabbi-yehudah-b-ilai» false h) ∧
   ∀ h, 1 ≤ h → h ≤ 6 → timing candidate true h = timing «rabbi-meir» true h

theorem mixed_rule (p : Person)
    (named : p = «rabbi-yehudah-b-pazi» ∨ p = «rabbi-shimon-b-yehotsadak») :
    resembles p «rabban-gamliel» := by
  refine ⟨named,?_,?_⟩ <;> intro h hl hr <;>
    simp [timing,«rabban-gamliel»,«rabbi-meir»,«rabbi-yehudah-b-ilai»]

theorem identifies_rule (q : Person)
    (listed : q = «rabbi-yehudah-b-ilai» ∨ q = «rabbi-meir» ∨ q = «rabban-gamliel»)
    (h : resembles «rabbi-shimon-b-yehotsadak» q) :
    q = «rabban-gamliel» := by
  have o := h.2.1 5 (by decide) (by decide)
  have t := h.2.2 5 (by decide) (by decide)
  rcases listed with rfl|rfl|rfl <;> simp [timing,«rabbi-meir»,«rabbi-yehudah-b-ilai»,«rabban-gamliel»] at o t ⊢

theorem category_needs_fifth (h : Nat) (valid : 1 ≤ h ∧ h ≤ 6) :
    timing «rabban-gamliel» true h ≠ timing «rabban-gamliel» false h ↔ h = 5 := by
  simp [timing,«rabban-gamliel»,«rabbi-meir»]
  split <;> simp <;> omega

theorem hour_alone_fails :
    ¬ ∃ f : Nat → Action, ∀ kind h, 1 ≤ h → h ≤ 6 → timing «rabban-gamliel» kind h = f h := by
  rintro ⟨f,h⟩
  exact (category_needs_fifth 5 (by decide)).mpr rfl
    ((h true 5 (by decide) (by decide)).trans (h false 5 (by decide) (by decide)).symm)

end Talmud.SearchHours
