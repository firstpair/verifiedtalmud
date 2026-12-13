import VerifiedTalmud.Catalog

namespace Talmud.LandGrades
open Catalog

/- SOURCE: Jerusalem Talmud Gittin 5:1:1,8. For a stock of all
three grades compare the anonymous schedule with Rabban Shimon's.
Index the latter under the later Rabban Shimon by convention. -/
inductive Grade where | best | middle | poorest
  deriving DecidableEq
open Grade
inductive Claim where | damages | debt | ketubah
  deriving DecidableEq
open Claim
inductive Selector where | lender | borrower | agent
  deriving DecidableEq
open Selector

def ordinary : Claim → Grade
  | damages => best
  | debt => middle
  | ketubah => poorest

def alternative (speaker : Person) (c : Claim) (g : Grade) : Prop :=
  speaker = «rabban-shimon-b-gamliel-(ii)» ∧
    g = if c = ketubah then middle else ordinary c

theorem changed_claim (c : Claim) :
    ¬ alternative «rabban-shimon-b-gamliel-(ii)» c (ordinary c) ↔ c = ketubah := by
  cases c <;> unfold alternative <;> decide

def selection (speaker : Person) (who : Selector) (g : Grade) : Prop :=
  speaker = «rebbi-simai» ∧ g = match who with
    | lender => best
    | borrower => poorest
    | agent => middle

theorem unique_selector (who : Selector) :
    selection «rebbi-simai» who (ordinary debt) ↔ who = agent := by
  cases who <;> unfold selection <;> decide

theorem competing_interests (who : Selector) (g : Grade) (h : selection «rebbi-simai» who g) :
    (g ≠ best ∧ g ≠ poorest) ↔ who = agent := by
  rw [h.2]
  cases who <;> decide

/- SOURCE: 5:1:10, together with 5:1:1 for all three grades.
MODELING: record a partial table. No inference about best plus
poorest alone. Only the ordinary ketubah and available grades enter.
The row for middle plus poorest records the schedule quoted in the
discussion, whose evidentiary scope is then challenged. -/
inductive Stock where
  | only (g : Grade) | upper | lower | gap | full
  deriving DecidableEq
open Stock

def recorded : Stock → Claim → Option Grade
  | only g, _ => some g
  | upper, c => some (if c = damages then best else middle)
  | lower, c => some (if c = ketubah then poorest else middle)
  | gap, _ => none
  | full, c => some (ordinary c)

theorem omission (s : Stock) (c : Claim) : recorded s c = none ↔ s = gap := by
  cases s <;> simp [recorded]

def extendsTable (f : Stock → Claim → Grade) : Prop :=
  ∀ s c g, recorded s c = some g → f s c = g

theorem creditor_underdetermined :
    ∃ f g, extendsTable f ∧ extendsTable g ∧ f gap debt = best ∧ g gap debt = poorest := by
  refine ⟨fun s c => (recorded s c).getD best, fun s c => (recorded s c).getD poorest,
    ?_, ?_, rfl, rfl⟩ <;> intro s c g h <;> simp [h]

theorem lower_collision (s : Stock) :
    (recorded s damages = some middle ∧ recorded s debt = some middle ∧
     recorded s ketubah = some poorest) ↔ s = lower := by
  cases s with
  | only g => cases g <;> decide
  | _ => decide

/- SOURCE: Zeira and Ila raise an analogy based on the two groups
of grades. Yose bar Abun in Rav Hisda's name allows an earlier
assignment to middle when the best was subsequently sold.
MODELING: test whether the quoted row rules out an analogy conditional
on no prior assignment. No precedent is asserted for that open case. -/
def analogy (first second : Person) (prior : Bool) (creditor : Grade) : Prop :=
  first = «rav-zera» ∧ second = «rabbi-ila-jerusalem» ∧ (prior = false → creditor = poorest)

def history (reporter authority : Person) (prior : Bool) (creditor : Grade) : Prop :=
  reporter = «rebbi-yose-b-rebbu-abun» ∧ authority = «rav-chisda» ∧
  prior = true ∧ creditor = middle

theorem prior_assignment (prior : Bool) (g : Grade) (row : recorded lower debt = some g) :
    analogy «rav-zera» «rabbi-ila-jerusalem» prior g ↔
    history «rebbi-yose-b-rebbu-abun» «rav-chisda» prior g := by
  have eq : g = middle := by simpa [recorded, eq_comm] using row
  subst g
  cases prior <;> unfold analogy history <;> decide

theorem history_limits_inference :
    ∃ f g : Bool → Grade,
      history «rebbi-yose-b-rebbu-abun» «rav-chisda» true (f true) ∧
      history «rebbi-yose-b-rebbu-abun» «rav-chisda» true (g true) ∧
      analogy «rav-zera» «rabbi-ila-jerusalem» false (f false) ∧ ¬ analogy «rav-zera» «rabbi-ila-jerusalem» false (g false) := by
  refine ⟨fun p => if p then middle else poorest, fun _ => middle, ?_⟩
  unfold analogy history
  decide

/- SOURCE: 5:1:11. Standard amounts of one or two hundred are
grouped. The other case is exactly one thousand. Rabbi Yose is
left as a textual label because the passage gives no patronymic.
The report via Simon and that via Abbahu are parallel disputes
about time, distinct from the dispute about grade. -/
inductive Amount where | standard | thousand
  deriving DecidableEq
open Amount
inductive Home where | fathers | husbands
  deriving DecidableEq
open Home

def yirmeyahGrade (p : Person) (amt : Amount) (g : Grade) : Prop :=
  p = «rabbi-yirmeyah» ∧ g = if amt = thousand then middle else poorest

def yoseGrade (_ : Amount) (g : Grade) : Prop := g = poorest

/-- Test whole numbered years 1 through 25 inclusively, with no
other impediment to the claim. The passage does not resolve a clock
instant at the end of the twenty-fifth year. -/
def timely (reporter authority : Person) (amt : Amount) (home : Home) (year : Nat) : Prop :=
  0 < year ∧
  ((reporter = «rabbi-simon» ∧ authority = «rabbi-yehoshua-b-levi» ∧
    (home = fathers ∨ year ≤ 25 ∨ amt = thousand)) ∨
   (reporter = «rabbi-abahu» ∧ authority = «rabbi-yochanan-b-napacha» ∧
    (home = fathers ∨ year ≤ 25)))

theorem exception_grade (amt : Amount) (g : Grade)
    (h : yirmeyahGrade «rabbi-yirmeyah» amt g) :
    ¬ yoseGrade amt g ↔ amt = thousand := by
  rw [h.2]
  cases amt <;> unfold yoseGrade <;> decide

theorem exception_time (amt : Amount) (home : Home) (year : Nat) :
    (timely «rabbi-simon» «rabbi-yehoshua-b-levi» amt home year ∧
     ¬ timely «rabbi-abahu» «rabbi-yochanan-b-napacha» amt home year) ↔
      amt = thousand ∧ home = husbands ∧ 25 < year := by
  have ne : «rabbi-simon» ≠ «rabbi-abahu» := by decide
  cases home <;> cases amt <;> simp [timely, ne, Ne.symm ne] <;> omega

theorem parallel_disputes (amt : Amount) (g : Grade)
    (h : yirmeyahGrade «rabbi-yirmeyah» amt g) :
    (¬ yoseGrade amt g) ↔
      ∃ home year, timely «rabbi-simon» «rabbi-yehoshua-b-levi» amt home year ∧
       ¬ timely «rabbi-abahu» «rabbi-yochanan-b-napacha» amt home year := by
  rw [exception_grade _ _ h]
  constructor
  · exact fun ht => ⟨husbands, 26, (exception_time ..).mpr ⟨ht, rfl, by decide⟩⟩
  · rintro ⟨home, year, k⟩
    exact ((exception_time ..).mp k).1

end Talmud.LandGrades
