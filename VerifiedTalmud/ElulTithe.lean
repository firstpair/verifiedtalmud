import VerifiedTalmud.Catalog

/-!
SOURCE: Bekhorot 57b:6–9, 58a:6–20, 58b:1–3. Ben Azzai
keeps Elul separate under rival traditions. Rava's three fives
are in consecutive Av, Elul and Tishrei, not the Tishrei and
following Av of 58a:17.
MODELING: Count eligible animals only, with each month below ten.
The test for taking one from a given month requires the participating
pair to total exactly ten under BOTH calendars. This extends the
logic of the example without determining procedure for larger groups.
The possible future grouping in 58b:2 is a separate conditional test.
-/

namespace Talmud.ElulTithe
open Catalog

inductive Month where
  | av | elul | tishrei
  deriving DecidableEq
open Month

def beforeElul (sage : Person) (e t : Nat) (m : Month) :=
  sage = «rabbi-meir» ∧ e+t = 10 ∧ (m = elul ∨ m = tishrei)

def beforeTishrei (p q : Person) (a e : Nat) (m : Month) :=
  p = «rabbi-elazar-b-shamua» ∧ q = «shimon-bar-yochai» ∧
    a+e = 10 ∧ (m = av ∨ m = elul)

def certain (interpreter authority : Person) (a e t : Nat) (m : Month) :=
  interpreter = «rava» ∧ authority = «shimon-b-azzai» ∧
  a < 10 ∧ e < 10 ∧ t < 10 ∧
  beforeElul «rabbi-meir» e t m ∧
  beforeTishrei «rabbi-elazar-b-shamua» «shimon-bar-yochai» a e m

theorem common_month (a e t : Nat) (m : Month) :
    (beforeElul «rabbi-meir» e t m ∧
     beforeTishrei «rabbi-elazar-b-shamua» «shimon-bar-yochai» a e m) ↔
    m = elul ∧ a = t ∧ a+e = 10 := by
  cases m <;> simp [beforeElul, beforeTishrei] <;> omega

theorem general_pattern (a e t : Nat) (m : Month) :
    certain «rava» «shimon-b-azzai» a e t m ↔
      m = elul ∧ 0 < e ∧ e < 10 ∧ a = 10-e ∧ t = a := by
  unfold certain
  rw [common_month]
  simp only [eq_self, true_and]
  grind

theorem equal_groups (n : Nat) (m : Month) :
    certain «rava» «shimon-b-azzai» n n n m ↔ m = elul ∧ n = 5 := by
  rw [general_pattern]
  grind

theorem possible_totals (n : Nat) :
    (∃ a e t, certain «rava» «shimon-b-azzai» a e t elul ∧ a+e+t = n) ↔
      11 ≤ n ∧ n ≤ 19 := by
  simp only [general_pattern]
  constructor
  · rintro ⟨a,e,t,h⟩
    omega
  · intro h
    exact ⟨n-10,20-n,n-10,by simp only [eq_self,true_and,and_true]; omega⟩

theorem recover_distribution (a e t n : Nat)
    (c : certain «rava» «shimon-b-azzai» a e t elul) (h : a+e+t = n) :
    a = n-10 ∧ e = 20-n ∧ t = n-10 := by
  rw [general_pattern] at c
  omega

theorem uncertain_future (a e t later : Nat)
    (c : certain «rava» «shimon-b-azzai» a e t elul) (small : later < 10) :
    (later < 10 ∧ 10 ≤ t+later) ↔ e ≤ later := by
  rw [general_pattern] at c
  omega

def adar (sage : Person) (length day : Nat) :=
  (sage = «rabbi-akiva» ∧ (length = 29 ∨ length = 30) ∧ day+15 = length+15) ∨
  (sage = «shimon-b-azzai» ∧ length = 29 ∧ day = 29)

theorem calendar_intersection (length day : Nat) :
    (adar «rabbi-akiva» length day ∧ adar «shimon-b-azzai» length day) ↔
    length = 29 ∧ day = 29 := by
  simp [adar, «rabbi-akiva», «shimon-b-azzai»]
  grind

theorem no_uniform_date :
    ¬ ∃ day, adar «rabbi-akiva» 29 day ∧ adar «rabbi-akiva» 30 day := by
  simp [adar, «rabbi-akiva», «shimon-b-azzai»]

def distinguish (authority : Person) (length day : Nat) :=
  authority = «shimon-b-azzai» ∧ 1 ≤ day ∧ day ≤ length

theorem last_secure_av (day : Nat) :
    (∀ length, (length = 29 ∨ length = 30) →
      distinguish «shimon-b-azzai» length day) ↔ day ≥ 1 ∧ day ≤ 29 := by
  simp only [distinguish, eq_self, true_and]
  constructor
  · intro h
    exact h 29 (Or.inl rfl)
  · intro h length hl
    omega

/-- SOURCE: 57b:11–58a:2 gives the availability rationale, and the
anonymous explanation at 58a:7 applies it to a smaller spring stock.
MODELING: "Available" means at least one remains. The same stock
faces extra potential sales if released earlier. No demand estimate. -/
def available (teacher : Person) (stock demand : Nat) :=
  teacher = «rabbi-tanhum-son-of-rav-hiyya-of-kefar-akko» ∧ demand < stock

def delayHelps (authority : Person) (stock late extra : Nat) :=
  authority = «shimon-b-azzai» ∧
  available «rabbi-tanhum-son-of-rav-hiyya-of-kefar-akko» stock late ∧
  ¬ available «rabbi-tanhum-son-of-rav-hiyya-of-kefar-akko» stock (late+extra)

theorem scarcity_window (stock late extra : Nat) :
    delayHelps «shimon-b-azzai» stock late extra ↔
    late < stock ∧ stock ≤ late+extra := by
  simp [delayHelps, available]

theorem first_exhausting_demand (stock late extra : Nat)
    (left : available «rabbi-tanhum-son-of-rav-hiyya-of-kefar-akko» stock late) :
    (delayHelps «shimon-b-azzai» stock late extra ∧
     ∀ d, d < extra → ¬ delayHelps «shimon-b-azzai» stock late d) ↔
    extra = stock-late := by
  simp only [scarcity_window]
  unfold available at left
  constructor
  · rintro ⟨h,k⟩
    by_cases hh : stock-late < extra
    · have := k (stock-late) hh
      omega
    · omega
  · intro h
    refine ⟨by omega, ?_⟩
    intros
    omega

end Talmud.ElulTithe
