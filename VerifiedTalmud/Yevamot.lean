import VerifiedTalmud.Catalog

/-!
# The starting point and endpoints of a three-month count

SOURCE: Yevamot 41b:19–42a:2 measures the interval from the husband's
death, even if release by ḥalitza comes later. Yevamot 43a:13–15
distinguishes betrothal from marriage and the ordinary case from nursing.

DISPUTE: Ameimar permits betrothal on day ninety. Rav Ashi invokes Rav
and Shmuel to challenge him. Ameimar disputes the applicability of their
report, which he assigns to the nursing case. The concluding anonymous
ruling excludes both endpoints. We label the argument as Rav Ashi's
challenge and do not attribute the disputed application to his sources.

SOURCE: Venice Jerusalem Talmud Yevamot 4:11:2 asks about recognition
of pregnancy. Rabbi Hiyya the Great is cited for most of each outer
month and the whole middle month. Assi says ninety full days. We follow
Schwab and Guggenheimer in reading Shmuel's brief remark as three full
thirty-day months. We leave Assi's catalog identity open.

MODELING: These are separate textual calculations. They make no medical
claim and do not determine eligibility in practice. In the Bavli model
the date of death is the origin, day one is the following day, and we
use ninety as the numerical interval under discussion. We extend the
two betrothal tests monotonically beyond their boundary. In the Jerusalem
model take a single window spanning three months of 29 or 30 days each.
Only a suffix of the first month and a prefix of the last are counted.
The middle month is complete. Lengths are inputs, not a reconstructed
calendar. The later example about five intervening months is separate.
-/

namespace Talmud.Yevamot

/-- Delay still outstanding at the time of release, in any one unit. -/
def remaining (term elapsed : Nat) := term - elapsed

theorem death_origin (term elapsed : Nat) :
    elapsed + remaining term elapsed = max elapsed term := by
  unfold remaining
  omega

theorem restart_excess (term elapsed : Nat) :
    term - remaining term elapsed = min elapsed term := by
  unfold remaining
  omega

def betrothal (argument : Person) (death proposed : Nat) : Prop :=
  (argument = Catalog.«amemar» ∧ death + 90 ≤ proposed) ∨
  (argument = Catalog.«rav-ashi» ∧ death + 90 < proposed)

/-- Count days strictly between the two named dates. -/
def interior (death proposed : Nat) := proposed - death - 1

theorem both_endpoints (death proposed : Nat) :
    betrothal Catalog.«rav-ashi» death proposed ↔
      90 ≤ interior death proposed := by
  simp [betrothal, interior, Catalog.«rav-ashi», Catalog.«amemar»]
  omega

theorem ninetieth_day_only (death proposed : Nat) :
    (betrothal Catalog.«amemar» death proposed ∧
      ¬ betrothal Catalog.«rav-ashi» death proposed) ↔ proposed = death + 90 := by
  simp [betrothal, Catalog.«rav-ashi», Catalog.«amemar»]
  omega

theorem first_admitted_by_both (death proposed : Nat) :
    (betrothal Catalog.«amemar» death proposed ∧
     betrothal Catalog.«rav-ashi» death proposed) ↔ death + 91 ≤ proposed := by
  simp [betrothal, Catalog.«rav-ashi», Catalog.«amemar»]
  omega

theorem one_day_short (death : Nat) :
    betrothal Catalog.«amemar» death (death + 90) ∧
    interior death (death + 90) = 89 ∧ interior death (death + 91) = 90 := by
  simp [betrothal, interior]

structure Window where
  first : Nat
  middle : Nat
  last : Nat
  left : Nat
  right : Nat
  bounds : 29 ≤ first ∧ first ≤ 30 ∧ 29 ≤ middle ∧ middle ≤ 30 ∧ 29 ≤ last ∧ last ≤ 30
  parts : 1 ≤ left ∧ left ≤ first ∧ 1 ≤ right ∧ right ≤ last

def Window.days (w : Window) := w.left + w.middle + w.right

def sufficient (p : Person) (w : Window) : Prop :=
  (p = Catalog.«rabbi-chiyya» ∧ w.first < 2 * w.left ∧ w.last < 2 * w.right) ∨
  (p = Catalog.«shmuel-(amora)» ∧ 90 ≤ w.days)

theorem ninety_iff (w : Window) :
    sufficient Catalog.«shmuel-(amora)» w ↔
      w.left = 30 ∧ w.middle = 30 ∧ w.right = 30 := by
  have hb := w.bounds
  have hp := w.parts
  simp [sufficient, Window.days, Catalog.«rabbi-chiyya», Catalog.«shmuel-(amora)»]
  omega

theorem full_implies_majorities (w : Window)
    (h : sufficient Catalog.«shmuel-(amora)» w) :
    sufficient Catalog.«rabbi-chiyya» w := by
  have hb := w.bounds
  obtain ⟨hl, _, hr⟩ := (ninety_iff w).mp h
  exact Or.inl ⟨rfl, by omega, by omega⟩

/-- With the middle month fixed, each edge must separately clear half.
The numerical floor alone does not suffice. -/
def minimum (w : Window) := w.first / 2 + 1 + w.middle + (w.last / 2 + 1)

theorem majority_floor (w : Window) (h : sufficient Catalog.«rabbi-chiyya» w) :
    minimum w ≤ w.days ∧
    (w.days = minimum w ↔ w.left = w.first / 2 + 1 ∧ w.right = w.last / 2 + 1) := by
  simp [sufficient, Catalog.«rabbi-chiyya», Catalog.«shmuel-(amora)»] at h
  unfold minimum Window.days
  omega

def balanced : Window := ⟨29, 30, 29, 15, 16, by decide, by decide⟩
def unbalanced : Window := ⟨29, 30, 29, 14, 17, by decide, by decide⟩

theorem equal_totals_opposite_results :
    balanced.days = 61 ∧ unbalanced.days = 61 ∧
      sufficient Catalog.«rabbi-chiyya» balanced ∧
      ¬ sufficient Catalog.«rabbi-chiyya» unbalanced := by
  simp [Window.days, balanced, unbalanced, sufficient, Catalog.«rabbi-chiyya»,
    Catalog.«shmuel-(amora)»]

theorem strict_example :
    sufficient Catalog.«rabbi-chiyya» balanced ∧
      ¬ sufficient Catalog.«shmuel-(amora)» balanced := by
  exact ⟨equal_totals_opposite_results.2.2.1,
    fun h => (by decide : balanced.left ≠ 30) ((ninety_iff balanced).mp h).1⟩

/-- Optimal uniform guarantee when only a lower bound on total days is known. -/
theorem sharp_uniform_bound (limit : Nat) :
    (∀ w : Window, limit ≤ w.days → sufficient Catalog.«rabbi-chiyya» w) ↔
      76 ≤ limit := by
  constructor
  · intro all
    by_cases small : limit ≤ 75
    · let w : Window := ⟨30, 30, 30, 15, 30, by decide, by decide⟩
      have h := all w small
      simp [sufficient, w, Window.days] at h
    · omega
  · intro h w hw
    have hb := w.bounds
    have hp := w.parts
    unfold Window.days at hw
    exact Or.inl ⟨rfl, by omega, by omega⟩

end Talmud.Yevamot
