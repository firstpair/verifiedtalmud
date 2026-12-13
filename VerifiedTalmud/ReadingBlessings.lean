import VerifiedTalmud.Catalog

namespace Talmud.ReadingBlessings
open Catalog

/- SOURCE: Jerusalem Megillah 3:7:2. Treat both "only" lists at
face value within the five cases considered here. Jonathan is the
observer of the Well reading, not the speaker claiming all songs.
MODELING: Separate special blessings from the opening and closing
blessings ordinarily owed at service boundaries. -/
inductive UnitText where | lev | deut | sea | well | commandments deriving DecidableEq
open UnitText

def curses (u : UnitText) := u = lev ∨ u = deut

def reply (asker teacher : Person) (u : UnitText) :=
  asker = «levi-b-pati» ∧ teacher = «rav-huna» ∧ curses u

def longer (via teacher : Person) (u : UnitText) :=
  via = «rabbi-simon» ∧ teacher = «rabbi-yehoshua-b-levi» ∧
  (curses u ∨ u = sea ∨ u = commandments)

def observed (visitor : Person) (special : UnitText → Prop) :=
  visitor = «rebbi-jonathan-the-scribe-of-gufta» ∧ special well

theorem more (u : UnitText) :
    (longer «rabbi-simon» «rabbi-yehoshua-b-levi» u ∧ ¬ reply «levi-b-pati» «rav-huna» u) ↔
      u = sea ∨ u = commandments := by
  cases u <;> simp [longer,reply,curses]

theorem wellOutside :
    ¬ observed «rebbi-jonathan-the-scribe-of-gufta» (reply «levi-b-pati» «rav-huna») ∧
    ¬ observed «rebbi-jonathan-the-scribe-of-gufta» (longer «rabbi-simon» «rabbi-yehoshua-b-levi») := by
  simp [observed,reply,longer,curses]

def both (first last special : Prop) := (first ∨ special) ∧ (last ∨ special)

theorem diagnostic (u : UnitText) (f l : Prop) :
    (both f l (longer «rabbi-simon» «rabbi-yehoshua-b-levi» u) ∧
     ¬ both f l (reply «levi-b-pati» «rav-huna» u)) ↔
      (u = sea ∨ u = commandments) ∧ ¬ (f ∧ l) := by
  have := more u
  unfold both
  grind

theorem witnessLimit (f l : Prop) :
    (∀ special, both f l (special well) →
      observed «rebbi-jonathan-the-scribe-of-gufta» special) ↔ ¬ (f ∧ l) := by
  constructor
  · intro h pair
    exact (h (fun _ => False) ⟨.inl pair.1,.inl pair.2⟩).2
  · unfold observed both
    grind

/- SOURCE: 3:7:4. The Hebrew names Hiyya of Jaffa and Jeremiah
before Zeira. The English omits Jeremiah. Use Hiyya as one named
transmitter. Model the ten names as slots 0 through 9 followed by
the collective phrase in slot 10. A cut marks a breath after a slot.
Only the continuity of these eleven units is tested. -/

def continuous (via source : Person) (cut : Nat → Prop) :=
  via = «rebbi-hiyya-b-rebbi-ada-from-yafo» ∧ source = «rav-zera» ∧
  ∀ i, i < 10 → ¬ cut i

def namesOnly (cut : Nat → Prop) := ∀ i, i < 9 → ¬ cut i

theorem finalPhrase (cut : Nat → Prop) :
    continuous «rebbi-hiyya-b-rebbi-ada-from-yafo» «rav-zera» cut ↔
      namesOnly cut ∧ ¬ cut 9 := by
  constructor
  · intro h
    exact ⟨fun i hi => h.2.2 i (by omega),h.2.2 9 (by decide)⟩
  · rintro ⟨a,b⟩
    refine ⟨rfl,rfl,fun i h => ?_⟩
    by_cases hi : i = 9
    · exact hi.symm ▸ b
    · exact a i (by omega)

theorem singlePause (k : Nat) :
    (namesOnly (fun i => i = k) ∧
      ¬ continuous «rebbi-hiyya-b-rebbi-ada-from-yafo» «rav-zera» (fun i => i = k)) ↔ k = 9 := by
  rw [finalPhrase]
  constructor
  · rintro ⟨hn,h⟩
    exact (Classical.byContradiction (fun ne => h ⟨hn,Ne.symm ne⟩))
  · rintro rfl
    exact ⟨fun i hi => by omega,fun h => h.2 rfl⟩

end Talmud.ReadingBlessings
