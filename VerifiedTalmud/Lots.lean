import VerifiedTalmud.Catalog

/-!
# Moses' two lotteries, Sanhedrin 17a:4–9 and Jerusalem Sanhedrin 1:4:7–9

SOURCE: The Bavli gives seventy marked slips and two blanks. The Jerusalem
account also transmits an alternative with seventy-two marked slips and
two blanks. Attribution of the first account to Rabbi Yehuda and the
second to Rabbi Nehemiah follows Guggenheimer, note 363. We make no claim
about the authorship of the Bavli's anonymous report.

MODELING: Each participant draws one slip without replacement. Every
permutation is admissible in the inventory test. We ask what is possible
before imposing any particular outcome or spacing of the slips. The text's
claims about divine intervention are outside the model.
-/

namespace Talmud.Lots
open Catalog

/-- True marks "elder" in the first lottery or "Levite" in the second. -/
def stock (marked other : Nat) : List Bool :=
  List.replicate marked true ++ List.replicate other false

def possible (marked other draws hits : Nat) : Prop :=
  ∃ taken left : List Bool, (taken ++ left).Perm (stock marked other) ∧
    taken.length = draws ∧ taken.count true = hits

private theorem partition (l : List Bool) :
    l.count true + l.count false = l.length := by
  induction l with
  | nil => rfl
  | cons b l ih => cases b <;> simp <;> omega

/-- The upper and lower bounds are sufficient as well as necessary.
The reverse proof constructs both the draw and the residual urn. -/
theorem feasible (m o d h : Nat) :
    possible m o d h ↔ h ≤ m ∧ h ≤ d ∧ d ≤ h + o := by
  constructor
  · rintro ⟨taken, left, perm, rfl, rfl⟩
    have ht := perm.count_eq true
    have hf := perm.count_eq false
    simp [stock, List.count_replicate] at ht hf
    have := partition taken
    omega
  · rintro ⟨hm, hd, ho⟩
    refine ⟨stock h (d-h), stock (m-h) (o-(d-h)), ?_, ?_, ?_⟩
    · rw [List.perm_iff_count]
      intro b
      cases b <;> simp [stock, List.count_replicate] <;> omega
    · simp [stock]; omega
    · simp [stock, List.count_replicate]

theorem forced_total (m o d : Nat) (hm : 0 < m) (ho : 0 < o) (hd : 0 < d) :
    (∃ h, possible m o d h ∧ ∀ k, possible m o d k → k = h) ↔ d = m + o := by
  constructor
  · rintro ⟨h,hp,unique⟩
    rw [feasible] at hp
    have lo := unique (d-o) ((feasible ..).mpr (by omega))
    have hi := unique (min m d) ((feasible ..).mpr (by omega))
    omega
  · intro eq
    refine ⟨m, (feasible ..).mpr (by omega), ?_⟩
    intro k hk
    rw [feasible] at hk
    omega

/-- Before drawing lots, Moses considers drawing equal numbers of elders
from all twelve tribes, or taking five from some and six from others. -/
def allocation (organizer : Person) (five six : Nat) : Prop :=
  organizer = moses ∧ five + six = 12 ∧ 5 * five + 6 * six = 70

theorem tribal_split (a b : Nat) :
    allocation moses a b ↔ a = 2 ∧ b = 10 := by
  simp [allocation]
  omega

theorem equal_quota_impossible (perTribe : Nat) :
    12 * perTribe < 70 ∨ 72 ≤ 12 * perTribe := by omega

/-- The Bavli gives the inventory directly. The Jerusalem readings are
modeled separately even when their inventories agree. -/
def bavli (organizer : Person) (draws hits : Nat) : Prop :=
  organizer = moses ∧ possible 70 2 draws hits

def jerusalem (organizer teacher : Person) (hits : Nat) : Prop :=
  organizer = moses ∧
    ((teacher = Person.yehuda ∧ possible 70 2 72 hits) ∨
     (teacher = «rabbi-nehemiyah» ∧ possible 72 2 72 hits))

private theorem separate : Person.yehuda ≠ «rabbi-nehemiyah» := by decide

theorem bavli_total (h : Nat) : bavli moses (12*6) h ↔ h = 70 := by
  simp [bavli, feasible]
  omega

theorem first_account (h : Nat) :
    jerusalem moses Person.yehuda h ↔ bavli moses 72 h := by
  simp [jerusalem, bavli, separate]

theorem alternatives (h : Nat) :
    jerusalem moses «rabbi-nehemiyah» h ↔ 70 ≤ h ∧ h ≤ 72 := by
  simp [jerusalem, Ne.symm separate, feasible]
  omega

theorem only_second (h : Nat) :
    (jerusalem moses «rabbi-nehemiyah» h ∧ ¬ jerusalem moses Person.yehuda h) ↔
      h = 71 ∨ h = 72 := by
  rw [alternatives, first_account, show bavli moses 72 h ↔ h = 70 from bavli_total h]
  omega

/-- The anonymous question about drawing only "elder" slips. -/
theorem all_marked_iff (speaker : Person) :
    jerusalem moses speaker 72 ↔ speaker = «rabbi-nehemiyah» := by
  simp [jerusalem, feasible]

/-- DISPUTE: Rabbi Shimon's account has Eldad and Medad remain in camp.
Holding the earlier urn fixed while reducing attendance is a counterfactual.
It is not a claim that Rabbi Shimon specified a particular urn. -/
def stayed (authority pair : Person) (draws : Nat) : Prop :=
  authority = «shimon-bar-yochai» ∧ pair = «eldad-and-medad» ∧ draws + 2 = 72

theorem absent_pair (d h : Nat)
    (hs : stayed «shimon-bar-yochai» «eldad-and-medad» d) :
    bavli moses d h ↔ 68 ≤ h ∧ h ≤ 70 := by
  simp [stayed] at hs
  simp [bavli, feasible]
  omega

theorem two_blanks_left (d : Nat)
    (hs : stayed «shimon-bar-yochai» «eldad-and-medad» d)
    (taken left : List Bool) (stocked : (taken ++ left).Perm (stock 70 2))
    (drawn : taken.length = d) :
    taken.count true = 70 ↔ left.count false = 2 := by
  have hf := stocked.count_eq false
  have := partition taken
  simp [stayed] at hs
  simp [stock] at hf
  omega

/-! ## Redemption of the firstborn, Bavli 17a:7–8, Jerusalem 1:4:7–8

The local Jerusalem witness repeats 22,000 in its two accounts.
Keep the explicit inventory of the Bavli here. Do not transfer an
extra-ticket reading of the elder lottery to this calculation.
-/
def redemption (organizer : Person) (levites paying : Nat) : Prop :=
  organizer = moses ∧ possible 22000 273 22273 levites ∧ levites + paying = 22273

theorem payment_count (l p : Nat) :
    redemption moses l p ↔ l = 22000 ∧ p = 273 := by
  simp only [redemption, feasible, true_and]
  omega

theorem redemption_sum (l p : Nat) (h : redemption moses l p) :
    5 * p = 1365 ∧ 5 * p + 5 * l = 5 * 22273 := by
  rw [payment_count] at h
  omega

/-- Rabban Yoḥanan ben Zakkai explains the 300 excess in the detailed
count as firstborn who cannot redeem others. The detailed aggregate
22,300 is supplied by the verse counts (Guggenheimer, note 370). -/
def reconciles (speaker : Person) (excluded available : Nat) : Prop :=
  speaker = «rabban-yochanan-b-zakkai» ∧ excluded = 300 ∧ available + excluded = 22300

theorem compatible_counts (l p : Nat) :
    (reconciles «rabban-yochanan-b-zakkai» 300 l ∧ l + p = 22273) ↔
      redemption moses l p := by
  rw [payment_count]
  simp [reconciles]
  omega

theorem all_levites_impossible (l p : Nat) (h : redemption moses l p) :
    ¬ possible l p (l+p) (l+p) := by
  rw [payment_count] at h
  rw [feasible]
  omega

end Talmud.Lots
