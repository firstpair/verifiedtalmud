import VerifiedTalmud.Catalog

/-!
# Mentioning and requesting rain, Mishnah Taanit 1:1–3

SOURCE: Eliezer distinguishes praise for rain in its season from requesting
rain now. Yehoshua's objection about year-round mention is not a ruling.
MODELING: Local comparisons of the Mishnah's dates, not a combined liturgical
calendar. We omit calculations of travel time, later reconciliation in the
Gemara and which prayers or weekdays actually permit a request.
-/

namespace Talmud.Rain

/-- MODELING: dates in the festival and then in Marcheshvan, numbered from one.
The concluding festival day is Shemini Atzeret, day eight. -/
inductive Autumn
  | festival (day : Nat) (valid : 1 ≤ day ∧ day ≤ 8)
  | marcheshvan (day : Nat) (valid : 1 ≤ day ∧ day ≤ 30)

/-- DISPUTE 1:1. The day has arrived, without specifying a service on that day.
Each relation records only the positions in this particular dispute. -/
def mentionBegan (p : Person) (d : Autumn) : Prop :=
  p = .eliezer ∨
    (p = Catalog.«rabbi-yehoshua-b-hananyah» ∧
      match d with
      | .festival day _ => day = 8
      | .marcheshvan .. => True)

/-- DISPUTE 1:3. The third is anonymous. Rabban Gamliel waits for the seventh
to allow time for the last pilgrim to reach the Euphrates. -/
def requestBegan (p : Option Person) : Autumn → Prop
  | .festival .. => False
  | .marcheshvan day _ => (p = none ∧ 3 ≤ day) ∨ (p = some .gamliel ∧ 7 ≤ day)

theorem mention_gap (day : Nat) (h : 1 ≤ day ∧ day ≤ 8) :
    (mentionBegan .eliezer (.festival day h) ∧
      ¬ mentionBegan Catalog.«rabbi-yehoshua-b-hananyah» (.festival day h)) ↔
    day < 8 := by
  have ne : Catalog.«rabbi-yehoshua-b-hananyah» ≠ Person.eliezer := by decide
  simp [mentionBegan, ne]
  omega

theorem request_gap (day : Nat) (h : 1 ≤ day ∧ day ≤ 30) :
    (requestBegan none (.marcheshvan day h) ∧
      ¬ requestBegan (some .gamliel) (.marcheshvan day h)) ↔
    3 ≤ day ∧ day < 7 := by
  simp [requestBegan]

/-- Across either choice of request date, both mention dates have passed. -/
theorem request_implies_both_mentions (d : Autumn) (p : Option Person)
    (h : requestBegan p d) :
    mentionBegan .eliezer d ∧ mentionBegan Catalog.«rabbi-yehoshua-b-hananyah» d := by
  cases d with
  | festival => contradiction
  | marcheshvan => exact ⟨Or.inl rfl, Or.inr ⟨rfl, trivial⟩⟩

theorem both_mentions_before_requests :
    let d := Autumn.festival 8 (by decide)
    mentionBegan .eliezer d ∧
      mentionBegan Catalog.«rabbi-yehoshua-b-hananyah» d ∧
      ¬ requestBegan none d ∧ ¬ requestBegan (some .gamliel) d :=
  ⟨Or.inl rfl, Or.inr ⟨rfl, rfl⟩, id, id⟩

inductive FestivalDay
  | sheminiAtzeret | firstPesach
  deriving DecidableEq

inductive Leader
  | first | last
  deriving DecidableEq

/-- SOURCE 1:2. The first and last leaders on each of two transition days. -/
def leaderMentions (p : Person) (d : FestivalDay) (l : Leader) : Prop :=
  p = .yehuda ∧ match d with
    | .sheminiAtzeret => l = .last
    | .firstPesach => l = .first

theorem leaders_reverse (l : Leader) :
    leaderMentions .yehuda .sheminiAtzeret l ↔
    ¬ leaderMentions .yehuda .firstPesach l := by
  cases l <;> simp [leaderMentions]

theorem exactly_one_leader (d : FestivalDay) :
    ∃ l, leaderMentions .yehuda d l ∧
      ∀ other, leaderMentions .yehuda d other → other = l := by
  cases d with
  | sheminiAtzeret => exact ⟨.last, ⟨rfl, rfl⟩, fun _ h => h.2⟩
  | firstPesach => exact ⟨.first, ⟨rfl, rfl⟩, fun _ h => h.2⟩

/-- DISPUTE 1:2. Compare the stated closing landmarks without assigning a
specific service to "until Passover has passed". Sample the spring just
before Passover, between its end and the end of Nisan, and just after Nisan.
The days of Passover itself are deliberately omitted. -/
inductive Spring
  | beforePesach | afterPesachInNisan | afterNisan
  deriving DecidableEq

def requestSeasonOpen (p : Person) (s : Spring) : Prop :=
  (p = .yehuda ∧ s = .beforePesach) ∨ (p = .meir ∧ s ≠ .afterNisan)

theorem spring_gap (s : Spring) :
    (requestSeasonOpen .meir s ∧ ¬ requestSeasonOpen .yehuda s) ↔
      s = .afterPesachInNisan := by
  have ne : Person.yehuda ≠ Person.meir := by decide
  cases s <;> simp [requestSeasonOpen, ne, Ne.symm ne]

end Talmud.Rain
