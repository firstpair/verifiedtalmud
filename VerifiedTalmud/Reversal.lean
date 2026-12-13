import VerifiedTalmud.Catalog

namespace Talmud.Reversal
open Catalog

/- SOURCE: Jerusalem Horayot 1:2:2. Distinguish being before the
court from joining the panel. In the unresolved exchange neither
side has refuted the other. The panel's instruction governs others
but not the dissenting scholar himself. -/
def audience (reporter teacher scholar : Person) (governs : Person → Prop) :=
  reporter = «rabbi-ammi» ∧ teacher = «rabbi-shimon-b-lakish» ∧
  ∀ x, governs x ↔ x ≠ scholar

theorem different_audiences (f : Person → Prop)
    (h : audience «rabbi-ammi» «rabbi-shimon-b-lakish» «shimon-b-azzai» f)
    (other : Person) (k : other ≠ «shimon-b-azzai») :
    f other ∧ ¬ f «shimon-b-azzai» := by
  exact ⟨(h.2.2 _).mpr k, fun a => (h.2.2 _).mp a rfl⟩

/- MODELING: Generalize Mana bar Tanhum's hundred to any nonempty
panel. Hold every other member in agreement. Under Rabbi's reply
only a missing distinguished member obstructs a decision. -/
def unanimous (teacher : Person) (panel votes : Nat) :=
  teacher = «rebbi-mana-b-tanhum» ∧ 0 < panel ∧ votes = panel

def mayProceed (teacher : Person) (missingDistinguished : Bool) :=
  teacher = rabi ∧ missingDistinguished = false

theorem seated_dissenter (panel : Nat) (h : 0 < panel) :
    unanimous «rebbi-mana-b-tanhum» panel panel ∧
    ¬ unanimous «rebbi-mana-b-tanhum» (panel+1) panel := by
  simp [unanimous,h]

theorem reconciliation (panel : Nat) (h : 0 < panel) (joined distinguished : Bool) :
    (unanimous «rebbi-mana-b-tanhum» (panel + joined.toNat) panel ∧
      mayProceed rabi (!joined && distinguished)) ↔
    joined = false ∧ distinguished = false := by
  cases joined <;> cases distinguished <;> simp [unanimous,mayProceed,h]

/- The Gemara asks whether retraction needs unanimity, then asks
which majority if a majority suffices. The following are conditional
consequences of the two majority readings only. -/
def majority (base votes : Nat) := base < 2 * votes

theorem threshold (base votes : Nat) : majority base votes ↔ base / 2 + 1 ≤ votes := by
  unfold majority
  omega

theorem gap (original remaining votes : Nat) :
    (majority remaining votes ∧ ¬ majority original votes) ↔
    remaining / 2 < votes ∧ votes ≤ original / 2 := by
  unfold majority
  omega

theorem attainable (original remaining : Nat) (h : 0 < remaining) :
    (∃ v, v ≤ remaining ∧ majority remaining v ∧ ¬ majority original v) ↔
    remaining / 2 < original / 2 := by
  constructor
  · rintro ⟨v,_,k⟩
    rw [gap] at k
    omega
  · intro k
    refine ⟨remaining / 2 + 1, by omega, ?_⟩
    rw [gap]
    omega

theorem deadlock (original remaining : Nat) (h : 0 < remaining) :
    (majority remaining remaining ∧ ¬ ∃ v, v ≤ remaining ∧ majority original v) ↔
    2 * remaining ≤ original := by
  unfold majority
  constructor
  · rintro ⟨_,k⟩
    exact Nat.le_of_not_gt (fun a => k ⟨remaining,Nat.le_refl _,a⟩)
  · rintro k
    refine ⟨by omega,?_⟩
    rintro ⟨v,l,m⟩
    omega

theorem hundred (panel votes : Nat) (h : unanimous «rebbi-mana-b-tanhum» panel 100) :
    (majority panel votes ↔ 51 ≤ votes) ∧
    (majority (panel - 10) votes ↔ 46 ≤ votes) ∧
    ((majority (panel - 10) votes ∧ ¬ majority panel votes) ↔ 46 ≤ votes ∧ votes ≤ 50) := by
  have size := h.2.2
  unfold majority
  omega

/- 1:2:5. Keep the conditional treatment of the reversed fat
rulings apart from the later named dispute on two instructions
about one category. Compare the two examples only. -/
inductive Acts where | twoMajorities | twoMinorities
open Acts

def total (speaker : Person) (a : Acts) (n : Nat) :=
  (speaker = «rabbi-meir» ∧ n = 1) ∨
  (speaker = «shimon-bar-yochai» ∧ n = (match a with
    | twoMajorities => 2
    | twoMinorities => 0))

theorem direction (a : Acts) (m s : Nat)
    (h : total «rabbi-meir» a m) (k : total «shimon-bar-yochai» a s) :
    (s = m + 1 ↔ a = twoMajorities) ∧ (m = s + 1 ↔ a = twoMinorities) := by
  have ne : «rabbi-meir» ≠ «shimon-bar-yochai» := by decide
  cases a <;> simp_all [total,Ne.symm ne]

/- 1:2:6. Interpret the first time as opportunity to hear and
the second as actual receipt, following the final example.
Only the waiting period is at issue. -/
def grace (reporter speaker : Person) (opportunity receipt now : Nat) :=
  reporter = «rav-zera» ∧
  ((speaker = «rabbi-meir» ∧ now < opportunity) ∨
   (speaker = «shimon-bar-yochai» ∧ now < receipt))

theorem notification_gap (opportunity receipt now : Nat) :
    (grace «rav-zera» «shimon-bar-yochai» opportunity receipt now ∧
     ¬ grace «rav-zera» «rabbi-meir» opportunity receipt now) ↔
      opportunity ≤ now ∧ now < receipt := by
  have ne : «rabbi-meir» ≠ «shimon-bar-yochai» := by decide
  simp [grace,ne,Ne.symm ne,and_comm]

end Talmud.Reversal
