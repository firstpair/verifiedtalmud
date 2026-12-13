import VerifiedTalmud.Catalog

namespace Talmud.ReadingStart
open Catalog

/- SOURCE: Jerusalem Megillah 2:4:1–4. The three mishnah
starting points, plus Rabbi Shimon ben Yohai's later start.
Rav's complete-scroll report names only the three original
positions. We do not extend that report silently to the fourth.

MODELING: order four textual landmarks. A reading starts at
one of them and runs to the end. For the extent test assume
that including extra earlier text cannot hurt. This is a test
of coverage, not a decision that every earlier start is valid. -/
inductive Point where | opening | jewishMan | after | thatNight
  deriving DecidableEq
open Point

def index : Point → Nat
  | opening => 0
  | jewishMan => 1
  | after => 2
  | thatNight => 3

def start (p : Person) (x : Point) :=
  (p = «rabbi-meir» ∧ x = opening) ∨
  (p = «rabbi-yehudah-b-ilai» ∧ x = jewishMan) ∨
  (p = «rabbi-yose-b-chalafta» ∧ x = after) ∨
  (p = «shimon-bar-yochai» ∧ x = thatNight)

def covers (p : Person) (actual : Point) :=
  ∃ x, start p x ∧ index actual ≤ index x

theorem extents (x : Point) :
    (covers «rabbi-meir» x ↔ x = opening) ∧
    (covers «rabbi-yehudah-b-ilai» x ↔ x = opening ∨ x = jewishMan) ∧
    (covers «rabbi-yose-b-chalafta» x ↔ x ≠ thatNight) ∧
    covers «shimon-bar-yochai» x := by
  cases x <;> simp [covers,start,«rabbi-meir»,«rabbi-yehudah-b-ilai»,
    «rabbi-yose-b-chalafta»,«shimon-bar-yochai»,index]

theorem identifies (p q : Person) (x y : Point) (a : start p x) (b : start q y) :
    (∀ z, covers p z ↔ covers q z) ↔ p = q := by
  refine ⟨fun h => ?_,fun e => by simp [e]⟩
  have hp := (h x).mp ⟨x,a,Nat.le_refl _⟩
  have hq := (h y).mpr ⟨y,b,Nat.le_refl _⟩
  rcases a with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;>
    rcases b with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;>
    simp [extents] at hp hq ⊢ <;> grind [extents]

/- The three figures are subjects of the exposition of תוקף.
The turning point of Haman and Mordekhai has its own wording. -/
def figure (p : Person) (x : Point) :=
  (p = «ahasuerus» ∧ x = opening) ∨
  (p = «mordekhai» ∧ x = jewishMan) ∨
  (p = «haman» ∧ x = after)

theorem turning_point (p : Person) (x : Point) (h : figure p x) :
    covers «rabbi-yose-b-chalafta» x ∧
    (¬ covers «rabbi-yehudah-b-ilai» x ↔ p = «haman») ∧
    (covers «rabbi-meir» x ↔ p = «ahasuerus») ∧
    (covers «rabbi-yehudah-b-ilai» x ∧ ¬ covers «rabbi-meir» x ↔ p = «mordekhai») := by
  rw [(extents x).1,(extents x).2.1,(extents x).2.2.1]
  rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> decide

def report (authority : Person) (requiresComplete : Point → Prop) :=
  authority = rav ∧ requiresComplete opening ∧ requiresComplete jewishMan ∧
  requiresComplete after

theorem scope (x : Point) :
    (∀ rule, report rav rule → rule x) ↔ x ≠ thatNight := by
  constructor
  · intro h
    exact h (fun t => t ≠ thatNight) ⟨rfl, by decide, by decide, by decide⟩
  · intro h rule a
    cases x
    · exact a.2.1
    · exact a.2.2.1
    · exact a.2.2.2
    · contradiction

theorem uncovered_position (x : Point) (h : start «shimon-bar-yochai» x) :
    ∃ a b, report rav a ∧ report rav b ∧ a x ∧ ¬ b x := by
  simp [start,«shimon-bar-yochai»,«rabbi-meir»,«rabbi-yehudah-b-ilai»,
    «rabbi-yose-b-chalafta»] at h
  subst x
  exact ⟨fun _ => True,fun t => t ≠ thatNight,⟨rfl,trivial,trivial,trivial⟩,
    ⟨rfl,by decide,by decide,by decide⟩,trivial,fun h => h rfl⟩

def passes (requiresComplete : Point → Prop) (required actual : Point)
    (whole inPublic divided : Prop) :=
  index actual ≤ index required ∧ (requiresComplete required → whole) ∧
  ¬ (inPublic ∧ divided)

theorem medium_and_extent (rule : Point → Prop) (a : report rav rule)
    (x y : Point) (hx : x ≠ thatNight) (whole inPublic divided : Prop) :
    passes rule x y whole inPublic divided ↔
    index y ≤ index x ∧ whole ∧ (inPublic → ¬ divided) := by
  simp [passes, (scope x).mpr hx rule a]

theorem later_start_cannot_cure (rule : Point → Prop) (a : report rav rule)
    (x y : Point) (hx : x ≠ thatNight) (inPublic divided : Prop) :
    ¬ passes rule x y False inPublic divided := by
  simp [medium_and_extent rule a x y hx]

/- SOURCE: :4. Distinguish the initial understanding, studying
the Mishnah, from repeating the reading by day. -/
def repeatAs (p : Option Person) (nightRead dayRead dayStudy : Prop) :=
  (p = none ∧ nightRead ∧ dayStudy) ∨
  (p = some «rebbi-abba-mari-the-babylonian» ∧ nightRead ∧ dayRead)

theorem distinguish_repetition (nightRead dayRead dayStudy : Prop) :
    (¬ (repeatAs none nightRead dayRead dayStudy ↔
        repeatAs (some «rebbi-abba-mari-the-babylonian») nightRead dayRead dayStudy)) ↔
    nightRead ∧ ¬ (dayRead ↔ dayStudy) := by
  simp [repeatAs]
  grind

end Talmud.ReadingStart
