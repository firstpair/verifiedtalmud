import VerifiedTalmud.Catalog

namespace Talmud.Bids
open Catalog

/- SOURCE: Arakhin 27a:15–16, 27b:4–10. Consider the top two
withdrawals with a third bid standing. Record liabilities in half
units to avoid rounding. In a joint withdrawal only the top bidder
covers the top increment. Both share the lower increment equally.
MODELING: extend the translated example to any increasing triple,
assuming full collection. No larger simultaneous group is modeled. -/
inductive Timing where | together | successive
  deriving DecidableEq
open Timing

def losses (speaker : Person) (whenLeft : Timing) (a b c high next : Nat) : Prop :=
  speaker = «rav-chisda» ∧ a < b ∧ b < c ∧
  match whenLeft with
  | together => high = 2*(c-b) + (b-a) ∧ next = b-a
  | successive => high = 2*(c-b) ∧ next = 2*(b-a)

theorem treasury (t : Timing) (a b c x y : Nat)
    (h : losses «rav-chisda» t a b c x y) :
    2*a + x + y = 2*c := by
  cases t <;> simp [losses] at h <;> omega

theorem burden_shift (a b c w x y z : Nat)
    (h : losses «rav-chisda» together a b c w x)
    (k : losses «rav-chisda» successive a b c y z) :
    w = y + (b-a) ∧ x + (b-a) = z ∧ y < w ∧ x < z := by
  simp [losses] at h k
  omega

theorem identify_timing (t : Timing) (a b c x y : Nat)
    (h : losses «rav-chisda» t a b c x y) :
    t = together ↔ 2*(c-b) < x := by
  cases t <;> simp [losses] at h ⊢ <;> omega

theorem split_example :
    losses «rav-chisda» together 30 40 50 (2*15) (2*5) ∧
    losses «rav-chisda» successive 30 40 50 (2*10) (2*10) := by
  unfold losses
  decide

theorem total_cannot_identify :
    ∃ x y z, x ≠ z ∧
      losses «rav-chisda» together 30 40 50 x y ∧
      losses «rav-chisda» successive 30 40 50 z z ∧ x+y = z+z :=
  ⟨30, 10, 20, by decide, split_example.1, split_example.2, rfl⟩

/- SOURCE: 27a:17, 27b:1–3,13–15,19–21 and 28a:1.
The added fifth of the resulting amount is a quarter of principal.
Use whole sela for bids and dinars for totals (four dinars per sela).
The rule for a matching appraisal concerns the amount conditional on
owner redemption. The priority question is kept separate. -/
def price (speaker : Person) (appraised : Bool) (owner rival total : Nat) : Prop :=
  speaker = «rav-chisda» ∧ owner ≤ rival ∧
    total = 4*rival + if appraised then rival else owner

theorem appraisal_increment (a b x y : Nat)
    (h : price «rav-chisda» false a b x) (k : price «rav-chisda» true a b y) :
    y = x + (b-a) ∧ (x = y ↔ a = b) := by
  simp [price] at h k
  omega

theorem initial_schedule (rival total : Nat) (lo : 20 ≤ rival) (hi : rival ≤ 24) :
    price «rav-chisda» false 20 rival total ↔
      total = 4*(rival+5) ∧ 100 ≤ total ∧ total ≤ 116 := by
  simp [price]
  omega

/-- Rava supplies an unmentioned peruta above twenty sela. Cross
multiply by four, leaving both the base and increment in perutot.
The strict comparison is an algebraic test without currency rounding. -/
def ravaBid (speaker : Person) (scale bid : Nat) : Prop :=
  speaker = rava ∧ 0 < scale ∧ bid = 20*scale + 1

theorem peruta_breaks_tie (u bid : Nat) (h : ravaBid rava u bid) :
    5*(20*u) = 4*(25*u) ∧ 4*(25*u) < 5*bid ∧
    (5*bid < 4*(26*u) ↔ 2 ≤ u) := by
  unfold ravaBid at h
  omega

/-- Rav Sheshet's case presupposes a sufficient initial bid. A
twenty-six sela offer exceeds twenty plus its supplement. The owner
can still choose to raise the bid. No general tie rule is inferred. -/
def reaches (speaker : Person) (owner rival : Nat) :=
  speaker = «rav-sheshet» ∧ 4*rival < 5*owner

theorem least_initial (owner : Nat) :
    reaches «rav-sheshet» owner 26 ↔ 21 ≤ owner := by
  simp [reaches]
  omega

theorem extra_dinar (owner : Nat) :
    (reaches «rav-sheshet» owner 26 ∧
       price «rav-chisda» false owner 26 (4*31+1)) ↔ owner = 21 := by
  rw [least_initial]
  simp [price]
  omega

theorem two_totals :
    ¬ reaches «rav-sheshet» 20 26 ∧ price «rav-chisda» false 20 26 (4*31) ∧
    reaches «rav-sheshet» 21 26 ∧ price «rav-chisda» false 21 26 (4*31+1) := by
  unfold reaches price
  decide

end Talmud.Bids
