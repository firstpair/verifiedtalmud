import VerifiedTalmud.Catalog

/-!
# One testimony or several? Makkot 6a and Jerusalem Makkot 1:5

SOURCE: Makkot 6a:3–4. Rava's time condition is explained by Ravina
as a limit on consecutive gaps. The Bavli says Ravina without a
patronymic; the catalog link to Ravina I is provisional.

MODELING: A nonempty sequence of witnesses is described by one gap
between successive speakers. The clock runs from the end of one account
to the beginning of the next. Speech itself contributes nothing to these
gaps. We use inclusive whole units, without estimating the duration of a
greeting. The global bound on the sum of pauses below is a comparison,
not a second attributed opinion.
-/

namespace Talmud.Testimony
open Catalog

def oneGroup (speaker interpreter : Person) (limit : Nat) (gaps : List Nat) : Prop :=
  speaker = rava ∧ interpreter = «ravina-(i)» ∧ ∀ g ∈ gaps, g ≤ limit

private theorem local_test (k : Nat) (xs : List Nat) :
    oneGroup rava «ravina-(i)» k xs ↔ ∀ g ∈ xs, g ≤ k := by
  simp [oneGroup]

theorem join_at_gap (k pause : Nat) (xs ys : List Nat) :
    oneGroup rava «ravina-(i)» k (xs ++ pause :: ys) ↔
      oneGroup rava «ravina-(i)» k xs ∧ pause ≤ k ∧ oneGroup rava «ravina-(i)» k ys := by
  simp [local_test]
  constructor
  · intro h
    exact ⟨fun g m => h g (.inl m), h pause (.inr (.inl rfl)), fun g m => h g (.inr (.inr m))⟩
  · rintro ⟨l, mid, r⟩ g (m | rfl | m)
    · exact l g m
    · exact mid
    · exact r g m

theorem total_bound (k : Nat) (xs : List Nat) (h : oneGroup rava «ravina-(i)» k xs) :
    xs.sum ≤ xs.length * k := by
  rw [local_test] at h
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have hx := h x (by simp)
    have tail := ih (fun y mem => h y (by simp [mem]))
    simp only [List.sum_cons, List.length_cons, Nat.add_mul, Nat.one_mul]
    omega

theorem sharp_bound (k : Nat) (xs : List Nat) (h : oneGroup rava «ravina-(i)» k xs) :
    xs.sum = xs.length * k ↔ ∀ x ∈ xs, x = k := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    rw [local_test] at h
    simp only [List.forall_mem_cons] at h
    have ht := (local_test k xs).mpr h.2
    have := total_bound k xs ht
    simp only [List.sum_cons, List.length_cons, Nat.add_mul, Nat.one_mul, List.forall_mem_cons]
    rw [← ih ht]
    omega

theorem maximal_chain (k n : Nat) :
    oneGroup rava «ravina-(i)» k (List.replicate n k) ∧
    (List.replicate n k).sum = n*k := by
  have h : ∀ x ∈ List.replicate n k, x = k := by
    intro x hx
    exact (List.mem_replicate.mp hx).2
  have valid := (local_test k _).mpr (fun x hx => Nat.le_of_eq (h x hx))
  exact ⟨valid, by simp⟩

theorem hundred_witnesses (k : Nat) (hk : 0 < k) :
    ∃ xs : List Nat, xs.length + 1 = 100 ∧ oneGroup rava «ravina-(i)» k xs ∧
      k < xs.sum := by
  obtain ⟨h,e⟩ := maximal_chain k 99
  exact ⟨List.replicate 99 k, by simp, h, by omega⟩

theorem same_total_different_groups (k : Nat) (hk : 0 < k) :
    [k,k].sum = [2*k,0].sum ∧ oneGroup rava «ravina-(i)» k [k,k] ∧
    ¬ oneGroup rava «ravina-(i)» k [2*k,0] := by
  simp [local_test]
  omega

/-- Breaking a long pause into two can restore continuity. Both new
pauses are nonnegative, and their sum is the old pause. -/
theorem split_pause (k g : Nat) :
    (¬ oneGroup rava «ravina-(i)» k [g] ∧
      ∃ a b, a+b = g ∧ oneGroup rava «ravina-(i)» k [a,b]) ↔ k < g ∧ g ≤ 2*k := by
  simp [local_test]
  intro hg
  constructor
  · rintro ⟨a,b,h⟩
    omega
  · intro h
    exact ⟨k,g-k,by omega⟩

/-! ## Disqualification: Jerusalem 1:5:1 and Bavli 6a:1–2,8–10

DISPUTE: Rabbi Yose retains the qualified remainder in civil matters.
Rabbi Yehuda HaNasi extends invalidation to both classes. We take as
input an already identified group of participating witnesses, with
qualified witnesses mutually independent. Merely observing the event
does not count as joining in the model. No inference from a numerical
quorum to credibility, or from invalidation to a remedy, is intended.
-/

inductive Matter where
  | civil | capital
  deriving DecidableEq

def usable (authority : Person) (kind : Matter) (valid invalid : Nat) : Prop :=
  2 ≤ valid ∧
    ((authority = «rabbi-yose-b-chalafta» ∧ (kind = .civil ∨ invalid = 0)) ∨
     (authority = rabi ∧ invalid = 0))

private theorem yose (m : Matter) (v d : Nat) :
    usable «rabbi-yose-b-chalafta» m v d ↔ 2 ≤ v ∧ (m = .civil ∨ d = 0) := by
  simp [usable, «rabbi-yose-b-chalafta», rabi]

private theorem rabbi (m : Matter) (v d : Nat) :
    usable rabi m v d ↔ 2 ≤ v ∧ d = 0 := by
  simp [usable, «rabbi-yose-b-chalafta», rabi]

theorem civil_gap (m : Matter) (v d : Nat) :
    (usable «rabbi-yose-b-chalafta» m v d ∧ ¬ usable rabi m v d) ↔
      m = .civil ∧ 2 ≤ v ∧ 0 < d := by
  rw [yose, rabbi]
  cases m <;> simp <;> omega

theorem minimum_group (n : Nat) :
    (∃ v d, v + d = n ∧ usable «rabbi-yose-b-chalafta» .civil v d ∧
      ¬ usable rabi .civil v d) ↔ 3 ≤ n := by
  simp only [civil_gap, true_and]
  constructor
  · rintro ⟨v,d,h⟩
    omega
  · intro h
    exact ⟨2,n-2,by omega, by omega⟩

/-- Appending a qualified witness to a group already containing one
invalid participant restores a civil quorum under one view only. -/
theorem restore_civil (v added : Nat) :
    (¬ usable «rabbi-yose-b-chalafta» .civil v 1 ∧
     usable «rabbi-yose-b-chalafta» .civil (v+added) 1 ∧
     ¬ usable rabi .civil (v+added) 1) ↔ v < 2 ∧ 2-v ≤ added := by
  rw [yose, yose, rabbi]
  simp
  omega

/-- Rava's intention test as applied to a single additional unqualified
observer. The other participants are already qualified. -/
def counted (questioner : Person) (intended : Bool) (n : Nat) : Prop :=
  questioner = rava ∧ n = (if intended then 1 else 0)

theorem observer_case (v d : Nat) (intent : Bool) (h : counted rava intent d) :
    (usable rabi .civil v d ↔ 2 ≤ v ∧ intent = false) ∧
    (usable «rabbi-yose-b-chalafta» .civil v d ↔ 2 ≤ v) := by
  rw [rabbi, yose, h.2]
  cases intent <;> simp

/-- Makkot 6a:10: Rav Yehuda transmits Shmuel's endorsement of Rabbi
Yose. Rav Naḥman endorses Rabbi Yehuda HaNasi. -/
def adopts (p : Person) (m : Matter) (v d : Nat) : Prop :=
  (p = «shmuel-(amora)» ∧ usable «rabbi-yose-b-chalafta» m v d) ∨
  (p = «rav-nachman-b-yaakov» ∧ usable rabi m v d)

theorem reported_difference (m : Matter) (v d : Nat) :
    (adopts «shmuel-(amora)» m v d ∧ ¬ adopts «rav-nachman-b-yaakov» m v d) ↔
    m = .civil ∧ 2 ≤ v ∧ 0 < d := by
  simpa [adopts, «shmuel-(amora)», «rav-nachman-b-yaakov»] using civil_gap m v d

end Talmud.Testimony
