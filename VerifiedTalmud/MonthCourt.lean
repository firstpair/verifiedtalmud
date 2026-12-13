import VerifiedTalmud.Catalog

/-!
SOURCE: Rosh Hashanah 25a:10, 25b:7–26a:2.
The reported length, the procedure at night and the qualifications
of those present are independent questions. This is textual arithmetic,
not a model of astronomical visibility or a fixed calendar.
-/
namespace Talmud.MonthCourt
open Catalog

def day := 24 * 1080

def tradition (p : Person) (n : Nat) :=
  p = «rabban-gamliel» ∧ n = 29 * day + day / 2 + 2 * 1080 / 3 + 73

theorem parts (n : Nat) (h : tradition «rabban-gamliel» n) :
    n / day = 29 ∧ n % day / 1080 = 12 ∧ n % 1080 = 793 := by
  rw [h.2]
  decide

theorem during_twenty_ninth (n elapsed : Nat) (h : tradition «rabban-gamliel» n)
    (early : elapsed < 29 * day) : elapsed < n := by
  rw [h.2]
  unfold day at *
  omega

theorem exact_margin (n extra : Nat) (h : tradition «rabban-gamliel» n) :
    n ≤ 29 * day + day / 2 + extra ↔ 793 ≤ extra := by
  rw [h.2]
  unfold day
  omega

theorem repeated_lower_bound (n : Nat) (h : tradition «rabban-gamliel» n)
    (gaps : List Nat) (valid : ∀ g ∈ gaps, n ≤ g) :
    gaps.length * 765433 ≤ gaps.sum := by
  have exactParts : n = 765433 := by rw [h.2]; decide
  induction gaps with
  | nil => simp
  | cons x xs ih =>
    have one := valid x (by simp)
    have rest := ih (fun g hg => valid g (by simp [hg]))
    simp only [List.length_cons,List.sum_cons,Nat.add_mul,Nat.one_mul]
    rw [Nat.add_comm x xs.sum]
    rw [exactParts] at one
    exact Nat.add_le_add rest one

/- DISPUTE: assess the pool of potential judges after two observers
stand to testify. The others need not have given testimony. -/
inductive Matter | month | capital deriving DecidableEq
open Matter
def capacity (p : Person) (m : Matter) (saw others : Nat) :=
  if p = «rabbi-akiva» ∧ m = capital then others else others + (saw - 2)

def enough (p : Person) (m : Matter) (saw others seats : Nat) :=
  2 ≤ saw ∧ seats ≤ capacity p m saw others

theorem calendar_agreement (s o : Nat) :
    (enough «rabbi-akiva» month s o 3 ↔ enough «rabbi-tarfon» month s o 3) ∧
    (enough «rabbi-akiva» month s o 3 ↔ 2 ≤ s ∧ 5 ≤ s + o) := by
  change ((2 ≤ s ∧ 3 ≤ o + (s-2)) ↔ (2 ≤ s ∧ 3 ≤ o + (s-2))) ∧
    ((2 ≤ s ∧ 3 ≤ o + (s-2)) ↔ _)
  omega

theorem three_observers (o : Nat) :
    enough «rabbi-akiva» month 3 o 3 ↔ 2 ≤ o := by
  rw [(calendar_agreement 3 o).2]
  omega

theorem disputed_pool (s o q : Nat) (m : Matter) :
    (enough «rabbi-tarfon» m s o q ∧ ¬enough «rabbi-akiva» m s o q) ↔
    m = capital ∧ o < q ∧ q + 2 ≤ s + o := by
  cases m
  · change ((2 ≤ s ∧ q ≤ o + (s-2)) ∧ ¬(2 ≤ s ∧ q ≤ o + (s-2))) ↔ _
    simp
  · change ((2 ≤ s ∧ q ≤ o + (s-2)) ∧ ¬(2 ≤ s ∧ q ≤ o)) ↔ _
    simp only [eq_self, true_and]
    omega

theorem no_spare_observer (m : Matter) (o q : Nat) :
    enough «rabbi-tarfon» m 2 o q ↔ enough «rabbi-akiva» m 2 o q := by
  cases m <;> simp [enough,capacity]

theorem outsiders_needed (s q : Nat) (h : 2 ≤ s) :
    (∀ o, enough «rabbi-akiva» capital s o q ↔ q ≤ o) ∧
    (∀ o, enough «rabbi-tarfon» capital s o q ↔ q - (s - 2) ≤ o) := by
  have ne : «rabbi-tarfon» ≠ «rabbi-akiva» := by decide
  simp [enough,capacity,h,ne]

/-- Rabbi Zeira's night case requires a separate hearing. The
daytime comparison presumes a full court of observers. -/
def ready (via : Person) (night : Bool) (s o : Nat) :=
  via = «rav-zera» ∧ if night then enough «rabbi-akiva» month s o 3 else 3 ≤ s

theorem night_changes (s o : Nat) (h : 3 ≤ s) :
    (ready «rav-zera» false s o ∧ ¬ready «rav-zera» true s o) ↔ s + o < 5 := by
  simp [ready,h,(calendar_agreement ..).2]
  omega

/- SOURCE: Moses is addressed together with Aaron. This excludes
a singleton without fixing a full panel size. -/
def addressed (onPanel : Person → Prop) :=
  onPanel moses ∧ onPanel aaron

theorem no_single_expert :
    ¬ ∃ expert, addressed (fun p => p = expert) := by
  rintro ⟨e,m,a⟩
  exact (by decide : moses ≠ aaron) (m.trans a.symm)

theorem two_do_not_force_three :
    ∃ onPanel, addressed onPanel ∧ ¬ ∃ p, onPanel p ∧ p ≠ moses ∧ p ≠ aaron := by
  exact ⟨fun p => p = moses ∨ p = aaron, ⟨.inl rfl,.inr rfl⟩,
    fun ⟨_,h,m,a⟩ => h.elim m a⟩

end Talmud.MonthCourt
