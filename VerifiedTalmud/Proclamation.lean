import VerifiedTalmud.Catalog

/-!
# How long and how specifically must a finder announce a lost object?

SOURCE: Mishnah Bava Metzia 2:6, Bavli 28a:12–13, Venice Yerushalmi
2:6:1 (marked halakhah ז in the following segment). Both witnesses give
three pilgrimage festivals and seven further days for Rabbi Yehuda.
The Bavli identifies Rabbi Meir's neighbors by the place of finding.
We do not combine the later arrangements: after the destruction, Bavli
28b:2 specifies venues and Yerushalmi 2:6:2 specifies three days.

DISPUTE: In Bavli 28a:20–22 Ravina infers the content of the announcement
from the timetable. Rava challenges the inference without committing to
either wording. The advocates of the two wordings in 28b:6–8 are Rav
Yehuda and Rav Nachman. Rav Yehuda is distinct from Rabbi Yehuda.
We follow the catalog for unqualified Ravina. The passage gives no patronymic.

MODELING: We consider a find requiring proclamation in the original setting.
The counts describe completed festival announcements and completed days of
notice after the third festival. The local knowledge test is an independent
input. We count one day for proclamation in the owner's response, leaving
open who speaks on that day. The German and English witnesses differ here.
For Ravina's test, allow one extra day to check belongings after a generic
notice. We model Rava's limit as refusing to require more than seven days,
not as a claim that the trip always fits. No ruling about title, proof of
ownership, or the point at which the finder may use the object follows.
-/

namespace Talmud.Proclamation

structure Record where
  festivals : Nat
  furtherDays : Nat
  neighborsKnow : Bool

def fulfilled (authority : Person) (s : Record) : Prop :=
  (authority = Catalog.«rabbi-meir» ∧ s.neighborsKnow = true) ∨
  (authority = Catalog.«rabbi-yehudah-b-ilai» ∧ 3 ≤ s.festivals ∧ 7 ≤ s.furtherDays)

theorem joint_test (s : Record) :
    (fulfilled Catalog.«rabbi-meir» s ∧ fulfilled Catalog.«rabbi-yehudah-b-ilai» s) ↔
      s.neighborsKnow = true ∧ 3 ≤ s.festivals ∧ 7 ≤ s.furtherDays := by
  simp [fulfilled, Catalog.«rabbi-meir», Catalog.«rabbi-yehudah-b-ilai»]

theorem neither_implies_other :
    (∃ s, fulfilled Catalog.«rabbi-meir» s ∧ ¬ fulfilled Catalog.«rabbi-yehudah-b-ilai» s) ∧
    (∃ s, fulfilled Catalog.«rabbi-yehudah-b-ilai» s ∧ ¬ fulfilled Catalog.«rabbi-meir» s) := by
  constructor
  · exact ⟨⟨3, 6, true⟩, by simp [fulfilled, Catalog.«rabbi-meir», Catalog.«rabbi-yehudah-b-ilai»]⟩
  · exact ⟨⟨3, 7, false⟩, by simp [fulfilled, Catalog.«rabbi-meir», Catalog.«rabbi-yehudah-b-ilai»]⟩

theorem last_day (f d : Nat) (localNotice : Bool) :
    (¬ fulfilled Catalog.«rabbi-yehudah-b-ilai» ⟨f,d,localNotice⟩ ∧
       fulfilled Catalog.«rabbi-yehudah-b-ilai» ⟨f,d+1,localNotice⟩) ↔
      3 ≤ f ∧ d = 6 := by
  simp [fulfilled, Catalog.«rabbi-meir», Catalog.«rabbi-yehudah-b-ilai»]
  omega

inductive Notice
  | generic | cloak
  deriving DecidableEq

def Notice.advocate : Notice → Person
  | .generic => Catalog.«rav-yehudah-b-yechezkel»
  | .cloak => Catalog.«rav-nachman-b-yaakov»

def inspection : Notice → Nat
  | .generic => 1
  | .cloak => 0

def required (n : Notice) (outbound inbound : Nat) : Nat :=
  outbound + inspection n + inbound + 1

/-- Is the allotted time defensible under this argument? The second
disjunct admits a full seven days even for a longer itinerary. -/
def defensible (argument : Person) (n : Notice) (outbound inbound days : Nat) : Prop :=
  (argument = Catalog.«ravina-(i)» ∧ required n outbound inbound ≤ days) ∨
  (argument = Catalog.«rava» ∧ min (required n outbound inbound) 7 ≤ days)

theorem ravina_distinguishes_iff (a b d : Nat) :
    (defensible Catalog.«ravina-(i)» .cloak a b d ∧
      ¬ defensible Catalog.«ravina-(i)» .generic a b d) ↔ d = a + b + 1 := by
  simp [defensible, required, inspection, Catalog.«ravina-(i)», Catalog.«rava»]
  omega

theorem travel_boundary (n : Notice) (trip : Nat) :
    defensible Catalog.«ravina-(i)» n trip trip 7 ↔
      trip ≤ 2 ∨ (trip = 3 ∧ n = .cloak) := by
  cases n <;> simp [defensible, required, inspection, Catalog.«ravina-(i)», Catalog.«rava»] <;> omega

theorem burden_gap (n : Notice) (a b d : Nat) :
    (defensible Catalog.«rava» n a b d ∧ ¬ defensible Catalog.«ravina-(i)» n a b d) ↔
      7 ≤ d ∧ d < required n a b := by
  simp [defensible, Catalog.«ravina-(i)», Catalog.«rava»]
  omega

/-- The fifteen-day journey mentioned in 28a:15 is already too long
even before counting the return. Rava's reply still admits seven days. -/
theorem distant_pilgrim (n : Notice) (back : Nat) :
    defensible Catalog.«rava» n 15 back 7 ∧ 7 < required n 15 back := by
  refine ⟨Or.inr ⟨rfl, Nat.min_le_right _ _⟩, ?_⟩
  unfold required
  omega

/-- Compare the positions on wording with a separate argument about time.
This does not assert that either advocate used that argument. -/
def compatible (argument advocate : Person) (d : Nat) : Prop :=
  ∃ n : Notice, n.advocate = advocate ∧ defensible argument n 3 3 d

theorem ravina_selects (p : Person) :
    compatible Catalog.«ravina-(i)» p 7 ↔ p = Catalog.«rav-nachman-b-yaakov» := by
  constructor
  · rintro ⟨n, rfl, h⟩
    cases n
    · simp [travel_boundary] at h
    · rfl
  · rintro rfl
    exact ⟨.cloak, rfl, (travel_boundary _ _).mpr (by simp)⟩

theorem rava_admits_both (p : Person) :
    compatible Catalog.«rava» p 7 ↔
      p = Catalog.«rav-yehudah-b-yechezkel» ∨ p = Catalog.«rav-nachman-b-yaakov» := by
  constructor
  · rintro ⟨n, rfl, _⟩
    cases n <;> simp [Notice.advocate]
  · rintro (rfl | rfl)
    · exact ⟨.generic, rfl, Or.inr ⟨rfl, Nat.min_le_right _ _⟩⟩
    · exact ⟨.cloak, rfl, Or.inr ⟨rfl, Nat.min_le_right _ _⟩⟩

theorem eighth_day (d : Nat) :
    compatible Catalog.«ravina-(i)» Catalog.«rav-yehudah-b-yechezkel» d ↔ 8 ≤ d := by
  constructor
  · rintro ⟨n, hn, h⟩
    cases n
    · simpa [defensible, Catalog.«ravina-(i)», Catalog.«rava», required, inspection] using h
    · simp [Notice.advocate, Catalog.«rav-nachman-b-yaakov», Catalog.«rav-yehudah-b-yechezkel»] at hn
  · intro hd
    exact ⟨.generic, rfl, Or.inl ⟨rfl, hd⟩⟩

end Talmud.Proclamation
