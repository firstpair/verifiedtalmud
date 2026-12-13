import VerifiedTalmud.Catalog

/-!
# Reciprocal debts, Jerusalem Ketubot 13:9 and Bavli Ketubot 110a

MODELING: nominal amounts in a single unit. Collectibility and timing
are separate questions. The witnesses do not use the same examples.
-/

namespace Talmud.MarriageAccount
open Catalog
set_option autoImplicit false

/-- DISPUTE: Jerusalem Ketubot 13:9:2. Rav Huna names the pair and
says "one said ... and the other said ...". Keep both assignments. -/
inductive Method where
  | offset | collect
  deriving DecidableEq

def report (via p q : Person) (m : Person → Method) : Prop :=
  via = «rav-huna» ∧ p = «rav-nachman-b-yaakov» ∧ q = «rav-sheshet» ∧
  m p ≠ m q

/-- The first amount is the larger written claim. In the oral case
the counterclaim is unavailable for separate collection under the
assumptions of this example. Setoff has already occurred under
the other view. No general rule about oral debts is assumed. -/
structure Receipts where
  larger : Nat
  smaller : Nat
  deriving DecidableEq

def receipts (m : Method) (big small : Nat) (written : Bool) : Receipts :=
  match m with
  | .offset => ⟨big - small, small - big⟩
  | .collect => ⟨big, if written then small else 0⟩

def sameBalance (x y : Receipts) : Prop :=
  x.larger + y.smaller = y.larger + x.smaller

theorem net_agreement (m : Person → Method)
    (r : report «rav-huna» «rav-nachman-b-yaakov» «rav-sheshet» m)
    (big small : Nat) (order : small ≤ big) (written : Bool) :
    sameBalance (receipts (m «rav-nachman-b-yaakov») big small written)
      (receipts (m «rav-sheshet») big small written) ↔
      written = true ∨ small = 0 := by
  have h := r.2.2.2
  cases e : m «rav-nachman-b-yaakov» <;> cases f : m «rav-sheshet» <;>
    cases written <;> simp [e, f, sameBalance, receipts] at * <;> omega

theorem gross_difference (big small : Nat) (order : small ≤ big) :
    let x := receipts .collect big small true
    let y := receipts .offset big small true
    x.larger + x.smaller = y.larger + y.smaller + 2 * small := by
  simp [receipts]
  omega

theorem oral_counterclaim (m : Person → Method)
    (r : report «rav-huna» «rav-nachman-b-yaakov» «rav-sheshet» m) :
    let a := receipts (m «rav-nachman-b-yaakov») 200 100 false
    let b := receipts (m «rav-sheshet») 200 100 false
    (a = ⟨100,0⟩ ∧ b = ⟨200,0⟩) ∨ (a = ⟨200,0⟩ ∧ b = ⟨100,0⟩) := by
  have h := r.2.2.2
  cases e : m «rav-nachman-b-yaakov» <;> cases f : m «rav-sheshet» <;>
    simp [e,f,receipts] at *

theorem report_underdetermines (method : Method) :
    ∃ m, report «rav-huna» «rav-nachman-b-yaakov» «rav-sheshet» m ∧
      m «rav-nachman-b-yaakov» = method := by
  let other := match method with
    | Method.collect => Method.offset
    | Method.offset => Method.collect
  refine ⟨fun p => if p = «rav-nachman-b-yaakov» then method else other, ?_⟩
  cases method <;> simp [report, other, «rav-nachman-b-yaakov», «rav-sheshet»]

/-- SOURCE: Bavli 110a:13–16, Rav Naḥman's explanation on Rav
Sheshet's behalf. The second borrowing precedes, coincides with
or follows the final day of the first five-year term. 'none'
stands for the Sages. Test only the need for a bridging loan. -/
def plausible (reader : Option Person) (second finalDay : Nat) : Prop :=
  (reader = some «admon» ∧ second < finalDay) ∨
  (reader = none ∧ second ≤ finalDay)

theorem last_day_only (second finalDay : Nat) :
    (plausible none second finalDay ∧ ¬ plausible (some «admon») second finalDay) ↔
    second = finalDay := by
  simp [plausible]
  omega

/-- Without the second loan's date, even the first loan's full
term cannot distinguish the contested case from agreement. -/
theorem term_alone_insufficient (finalDay : Nat) (h : 0 < finalDay) :
    ∃ earlier, earlier < finalDay ∧
      plausible (some «admon») earlier finalDay ∧ plausible none earlier finalDay ∧
      ¬ plausible (some «admon») finalDay finalDay ∧ plausible none finalDay finalDay := by
  refine ⟨finalDay-1, ?_⟩
  simp [plausible]
  omega

/-- DISPUTE: Bavli 110a:17–18. With no inherited land, Rami bar
Ḥama's proposal gives the other party a right without actual receipt.
Rava's first objection requires two actual collections. -/
def fitsText (reader : Person) (orphans creditor claim : Nat) : Prop :=
  0 < orphans ∧ 0 < claim ∧ creditor ≤ claim ∧
    (reader = «rami-b-hama» ∨ (reader = «rava» ∧ 0 < creditor))

theorem potential_only (orphans creditor claim : Nat) :
    (fitsText «rami-b-hama» orphans creditor claim ∧
      ¬ fitsText «rava» orphans creditor claim) ↔
    0 < orphans ∧ 0 < claim ∧ creditor = 0 := by
  simp [fitsText, «rami-b-hama», «rava»]
  omega

/-- SOURCE: Rav Naḥman in the name of Rabba bar Avuha.
MODELING: land collected on the father's debt becomes available
to his creditor. Assume full exercise up to the smaller amount. -/
def recourse (reporter source : Person) (land claim paid : Nat) : Prop :=
  reporter = «rav-nachman-b-yaakov» ∧ source = «rabbah-b-avuha» ∧
  paid = min land claim

theorem return_of_land (land claim paid : Nat)
    (h : recourse «rav-nachman-b-yaakov» «rabbah-b-avuha» land claim paid)
    (hl : 0 < land) (hc : 0 < claim) :
    fitsText «rava» land paid claim ∧ paid ≠ 0 ∧
      (paid = land ↔ land ≤ claim) := by
  have x := h.2.2
  simp [fitsText, «rami-b-hama», «rava»]
  omega

theorem full_return (amount paid : Nat) (pos : 0 < amount)
    (h : recourse «rav-nachman-b-yaakov» «rabbah-b-avuha» amount amount paid) :
    fitsText «rava» amount paid amount ∧ paid = amount ∧
      sameBalance ⟨amount,paid⟩ ⟨0,0⟩ := by
  have k := return_of_land amount amount paid h pos pos
  have eq := k.2.2.mpr (Nat.le_refl amount)
  exact ⟨k.1, eq, by simp [sameBalance, eq]⟩

end Talmud.MarriageAccount
