import VerifiedTalmud.Catalog

/-!
# Yoma. Can a count establish the order of service?

SOURCE: Bavli 32a:2–9 and 71a:1–7. Each service block in one color of
garments requires an immersion, including the first. Total accounting
allows two sanctifications of hands and feet per block. Their placement
is a separate question (31b:9–32a:1, Jerusalem Talmud Yoma 3:6).
MODELING: We retain only services necessary for the ordering argument.
Adjacent tasks in the same garments need no new immersion in this model.
These lists are projections of the service, never exhaustive schedules.
-/

namespace Talmud.Yoma
open Catalog

inductive Garment where
  | gold | white
  deriving DecidableEq
open Garment

def changes (current : Garment) : List Garment → Nat
  | [] => 0
  | next :: rest => (if current = next then 0 else 1) + changes next rest

def immersions : List Garment → Nat
  | [] => 0
  | g :: gs => 1 + changes g gs

theorem changes_bound (g : Garment) (gs : List Garment) :
    changes g gs ≤ gs.length := by
  induction gs generalizing g with
  | nil => exact Nat.le_refl 0
  | cons h hs ih =>
    have := ih h
    rw [changes, List.length_cons]
    split <;> omega

theorem same_garments (xs ys : List Garment) (g : Garment) :
    immersions (xs ++ g :: g :: ys) = immersions (xs ++ g :: ys) := by
  have aux (p : Garment) : changes p (xs ++ g :: g :: ys) = changes p (xs ++ g :: ys) := by
    induction xs generalizing p with
    | nil => simp [changes]
    | cons x xs ih => simp only [List.cons_append, changes, ih]
  cases xs with
  | nil => simp [immersions, changes]
  | cons x xs =>
    simp only [List.cons_append, immersions]
    have h := aux x
    simp only [List.cons_append, changes, ite_true, Nat.zero_add] at h
    rw [h]

theorem inserted_service (xs ys : List Garment) (g h : Garment) (ne : g ≠ h) :
    immersions (xs ++ g :: h :: g :: ys) = immersions (xs ++ g :: g :: ys) + 2 := by
  have aux (p : Garment) :
      changes p (xs ++ g :: h :: g :: ys) = changes p (xs ++ g :: g :: ys) + 2 := by
    induction xs generalizing p with
    | nil => simp [changes, ne, Ne.symm ne]; omega
    | cons x xs ih =>
      simp only [List.cons_append, changes, ih]
      omega
  cases xs with
  | nil => simp [immersions, changes, ne, Ne.symm ne]; omega
  | cons x xs =>
    simp only [List.cons_append, immersions]
    have h' := aux x
    simp only [List.cons_append, changes, ite_true, Nat.zero_add] at h'
    omega

inductive Task where
  | morning | inner | retrieval | rams | outsideGoat | evening
  deriving DecidableEq
open Talmud.Yoma.Task

def garments : Task → Garment
  | inner | retrieval => white
  | _ => gold

def totals (tasks : List Task) : Nat × Nat :=
  let n := immersions (tasks.map garments)
  (n, 2 * n)

def textual : List Task := [morning, inner, retrieval, rams, evening]
def reordered : List Task := [morning, inner, rams, retrieval, evening]

def received (speaker : Person) (tasks : List Task) : Prop :=
  speaker = «rav-chisda» ∧ totals tasks = (5,10)

theorem hisda_contrast :
    totals textual = (3,6) ∧ ¬ received «rav-chisda» textual ∧
    received «rav-chisda» reordered := by
  unfold received
  decide

/-- Zeira's question inserts an additional service between the two
white-clad tasks. Its omission restores the written sequence. -/
def proposal (speaker : Person) (tasks : List Task) : Prop :=
  speaker = «rav-zera» ∧ tasks = [morning, inner, outsideGoat, retrieval, rams, evening]

theorem count_insufficient :
    ∃ tasks, proposal «rav-zera» tasks ∧ tasks.erase outsideGoat = textual ∧
      received «rav-chisda» tasks ∧ tasks ≠ reordered := by
  refine ⟨[morning, inner, outsideGoat, retrieval, rams, evening], ?_⟩
  unfold proposal received
  decide

/-- Abaye tests the first service in gold after the white-clad service
of the day. Drop the morning and inner tasks from the projected lists. -/
def firstExit (speaker : Person) (tasks : List Task) : Prop :=
  speaker = abaye ∧ ((tasks.drop 2).dropWhile (fun t => garments t == white)).head? = some rams

/-- Rava's argument requires a return to white for retrieval. Restrict
this test to our lists, with one inner service and one retrieval. -/
def returned (speaker : Person) (tasks : List Task) : Prop :=
  speaker = rava ∧ gold ∈ ((tasks.drop 2).takeWhile (· != retrieval)).map garments

theorem zeira_objection (tasks : List Task) (h : proposal «rav-zera» tasks) :
    returned rava tasks ∧ ¬ firstExit abaye tasks := by
  rw [h.2]
  unfold returned firstExit
  decide

theorem distinct_tests :
    firstExit abaye textual ∧ ¬ returned rava textual ∧
    firstExit abaye reordered ∧ returned rava reordered := by
  unfold firstExit returned
  decide

theorem among_candidates (tasks : List Task)
    (h : tasks = textual ∨ tasks = reordered ∨ proposal «rav-zera» tasks) :
    (received «rav-chisda» tasks ∧ firstExit abaye tasks) ↔ tasks = reordered := by
  rcases h with rfl | rfl | ⟨_, rfl⟩ <;> unfold received firstExit <;> decide

/-! ## Why the two totals agree in the Bavli, 31b:9–32a:1

For n internal changes there are n+1 immersions. Meir's accounting puts
two sanctifications at the start. The Sages assign one at the start and
one on the return to ordinary clothes. Both count two per internal change.
-/

def allocation (speaker : Person) (initial final : Nat) : Prop :=
  speaker = Person.meir ∧ initial = 2 ∧ final = 0

theorem equal_totals (n initial final : Nat) (h : allocation Person.meir initial final) :
    initial + 2*n + final = 1 + 2*n + 1 ∧ 1 + 2*n + 1 = 2*(n+1) := by
  unfold allocation at h
  omega

theorem missing_last (n : Nat) :
    1 + 2*n < 2*(n+1) ∧ (∀ k : Nat, 1 + 2*n + k = 2*(n+1) ↔ k = 1) := by
  exact ⟨by omega, fun k => by omega⟩

/-! ## Jerusalem Talmud Yoma 3:6:1–3,8

Model an internal change by the ordered times of undressing, first
sanctification, immersion, dressing and second sanctification. Rabbi
Yudan's reply makes the dressing step explicit in Rabbi Meir's order.
-/

structure Change where
  strip : Nat
  first : Nat
  bath : Nat
  dress : Nat
  second : Nat

def explains (commentator teacher : Person) (c : Change) : Prop :=
  commentator = «rabbi-yudan» ∧ teacher = Person.meir ∧
  c.strip < c.first ∧ c.first < c.bath ∧ c.bath < c.dress ∧ c.dress < c.second

def sages (c : Change) : Prop :=
  c.first < c.strip ∧ c.strip < c.bath ∧ c.bath < c.dress ∧ c.dress < c.second

def exchange (c : Change) : Change := {c with first := c.strip, strip := c.first}

theorem order_exchange (c : Change) :
    explains «rabbi-yudan» Person.meir c ↔ sages (exchange c) := by
  simp [explains, sages, exchange]

theorem order_disagreement (c : Change) (h : explains «rabbi-yudan» Person.meir c) :
    ¬ sages c ∧ c.first < c.bath ∧ c.bath < c.second ∧ c.dress < c.second := by
  unfold explains at h
  unfold sages
  omega

theorem washing_alone :
    ∃ c, c.strip < c.first ∧ c.first < c.bath ∧ c.bath < c.second ∧
      ¬ explains «rabbi-yudan» Person.meir c := by
  refine ⟨⟨0,1,2,4,3⟩, ?_⟩
  unfold explains
  decide

/-- Only the weak conclusion of the a fortiori argument, before
the independent analogy between undressing and dressing. -/
def weakInference (speaker : Person) (daily : Nat) : Prop :=
  speaker = «rabbi-elazar-b-shimon» ∧ 1 ≤ daily

theorem one_daily_is_possible (baths : Nat) (positive : 0 < baths) :
    ∃ daily, weakInference «rabbi-elazar-b-shimon» daily ∧ daily < 2*baths := by
  exact ⟨1, ⟨rfl, Nat.le_refl 1⟩, by omega⟩

end Talmud.Yoma
