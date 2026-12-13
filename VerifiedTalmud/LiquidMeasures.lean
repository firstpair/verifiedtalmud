import VerifiedTalmud.Catalog

/-!
SOURCE: Menachot 87b:19–23, 88a:1–14,20, 88b:2–9, 89a:16.
Distinguish Rabbi Shimon in the inventory dispute from Rabbi Shimon
son of Rabbi on the lamps. The two spellings for the son of Tzadok
and multiple catalog candidates are not resolved here.
MODELING: Exact nominal volumes in eighths of a log. Full pours
are added with no loss, estimation, fractional fills or subtraction.
This tests physical reachability, distinct from authorization. For
the lamp question use a hypothetical range of replacement amounts,
without deciding how to measure the missing portion. The separate
discussion of "full" uses arbitrary integral units.
-/

namespace Talmud.LiquidMeasures
open Catalog

def vessel (p : Person) (n : Nat) :=
  n ∈ [2,4,8,24,32,48] ∨
  ((p = «rabbi-meir» ∨ p = «rabbi-yehudah-b-ilai») ∧ n = 96) ∨
  (p = «shimon-bar-yochai» ∧ n = 12)

theorem changed_inventory (n : Nat) :
    (¬ (vessel «rabbi-yehudah-b-ilai» n ↔ vessel «shimon-bar-yochai» n)) ↔
    n = 12 ∨ n = 96 := by
  simp [vessel, «rabbi-yehudah-b-ilai», «shimon-bar-yochai», «rabbi-meir»]
  omega

def byPouring (sage : Person) (target : Nat) :=
  ∃ pours : List Nat, (∀ n ∈ pours, vessel sage n) ∧ pours.sum = target

theorem pourable (sage : Person) (target : Nat) :
    byPouring sage target ↔ target % 2 = 0 := by
  constructor
  · rintro ⟨xs, h, rfl⟩
    induction xs with
    | nil => simp
    | cons a xs ih =>
      have ha := h a (by simp)
      have ht := ih (fun n hn => h n (by simp [hn]))
      simp [vessel] at ha
      simp only [List.sum_cons]
      omega
  · intro he
    refine ⟨List.replicate (target/2) 2, ?_, ?_⟩
    · intro n hn
      have : n = 2 := (List.mem_replicate.mp hn).2
      simp [vessel, this]
    · simp
      omega

theorem same_reach (n : Nat) :
    byPouring «rabbi-meir» n ↔ byPouring «shimon-bar-yochai» n := by
  rw [pourable, pourable]

theorem repeated_measure_objection :
    (byPouring «rabbi-meir» 12 ∧ ¬ vessel «rabbi-meir» 12) ∧
    (∀ n, n = 4 ∨ n = 8 → ∃ k : Nat, n = k*2 ∧ k > 1) := by
  rw [pourable]
  constructor
  · simp [vessel, «rabbi-meir», «shimon-bar-yochai»]
  · intro n h
    exact ⟨n/2, by omega⟩

def full (interpreter sage : Person) (specified actual : Nat) :=
  interpreter = «abaye» ∧
  ((sage = «rabbi-meir» ∧ actual = specified) ∨
   (sage = «rabbi-yehudah-b-ilai» ∧ specified ≤ actual))

theorem surplus_only (s a : Nat) :
    (full «abaye» «rabbi-yehudah-b-ilai» s a ∧
     ¬ full «abaye» «rabbi-meir» s a) ↔ a > s := by
  simp [full, «rabbi-meir», «rabbi-yehudah-b-ilai»]
  omega

theorem exact_total (s t a b : Nat)
    (left : full «abaye» «rabbi-yehudah-b-ilai» s a)
    (right : full «abaye» «rabbi-yehudah-b-ilai» t b) :
    a+b = s+t ↔ full «abaye» «rabbi-meir» s a ∧ full «abaye» «rabbi-meir» t b := by
  simp [full, «rabbi-meir», «rabbi-yehudah-b-ilai»] at left right ⊢
  omega

def portion (sage : Person) (items oil : Nat) :=
  (sage = «rabbi-chiyya» ∧ oil = items*2) ∨
  (sage = «rabbi-shimon-b-rabbi» ∧ oil = items*4)

theorem lamps_and_loaves (n m oil : Nat)
    (lamps : portion «rabbi-shimon-b-rabbi» n oil) :
    portion «rabbi-chiyya» m oil ↔ m = 2*n := by
  simp [portion, «rabbi-shimon-b-rabbi», «rabbi-chiyya»] at lamps ⊢
  omega

theorem lamp_count (n : Nat) :
    portion «rabbi-shimon-b-rabbi» n 28 ↔ n = 7 := by
  simp [portion, «rabbi-shimon-b-rabbi», «rabbi-chiyya»]
  omega

def options (questioner : Person) (partialAmount oil : Nat) :=
  questioner = «rabbi-zerika» ∧ (oil = 4 ∨ oil = partialAmount)

def refill (answerer : Person) (oil : Nat) :=
  answerer = «rabbi-yirmeyah» ∧ oil = 4

theorem inventory_forces_full (missing oil : Nat) (h : missing % 2 = 1)
    (opt : options «rabbi-zerika» missing oil) :
    byPouring «rabbi-meir» oil ↔ refill «rabbi-yirmeyah» oil := by
  rw [pourable]
  simp [options, refill] at opt ⊢
  omega

theorem quantity_alone_inconclusive :
    ∃ oil, options «rabbi-zerika» 2 oil ∧ byPouring «rabbi-meir» oil ∧
      ¬ refill «rabbi-yirmeyah» oil := by
  refine ⟨2, ?_⟩
  rw [pourable]
  simp [options, refill]

theorem all_cases (f : Nat → Nat)
    (choice : ∀ m, 0 < m → m < 4 → options «rabbi-zerika» m (f m))
    (uniform : (∀ m, 0 < m → m < 4 → f m = m) ∨
               (∀ m, 0 < m → m < 4 → f m = 4))
    (feasible : ∀ m, 0 < m → m < 4 → byPouring «rabbi-meir» (f m)) :
    ∀ m, 0 < m → m < 4 → refill «rabbi-yirmeyah» (f m) := by
  have h := (inventory_forces_full 1 (f 1) rfl (choice 1 (by decide) (by decide))).mp
    (feasible 1 (by decide) (by decide))
  rcases uniform with h'|h'
  · have := h' 1 (by decide) (by decide)
    unfold refill at h
    omega
  · exact fun m lo hi => ⟨rfl, h' m lo hi⟩

end Talmud.LiquidMeasures
