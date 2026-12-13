import VerifiedTalmud.Catalog

/-!
# Disparity between value and price (Bava Metzia 49b, 50b)

SOURCE: The local Wikisource and Davidson witnesses agree on the four
transactions at 49b:7–9 and the rejected and retained readings at 49b:10–13.
The examples on 49b concern the *measure*. The remedies on 50b:8–9
concern the *effect* of a disparity once measured. Keep those questions
independent. Nothing here infers a ruling on a contemporary sale.

MODELING: Positive integral amounts expressed in the same units. Ignore
other conditions of eligibility. An exact comparison avoids rounding.
-/

namespace Talmud.Price
open Catalog

def gap (value price : Nat) : Nat := (value - price) + (price - value)

/-- DISPUTE, 49b:7–9. Shmuel includes the money paid as a second base.
We deliberately leave disparities that straddle the threshold without
equality unclassified under Shmuel. -/
def sixth (speaker : Person) (v p : Nat) : Prop :=
  0 < v ∧ 0 < p ∧
    ((speaker = rav ∧ 6 * gap v p = v) ∨
     (speaker = «shmuel-(amora)» ∧ (6 * gap v p = v ∨ 6 * gap v p = p)))

private theorem different : rav ≠ «shmuel-(amora)» := by decide

private theorem byValue (v p : Nat) :
    sixth rav v p ↔ 0 < v ∧ 0 < p ∧ 6 * gap v p = v := by
  simp [sixth, different]

private theorem eitherBase (v p : Nat) :
    sixth «shmuel-(amora)» v p ↔
      0 < v ∧ 0 < p ∧ (6 * gap v p = v ∨ 6 * gap v p = p) := by
  simp [sixth, Ne.symm different]

theorem rav_family (v p : Nat) :
    sixth rav v p ↔ ∃ d : Nat, 0 < d ∧ v = 6*d ∧ (p = 5*d ∨ p = 7*d) := by
  rw [byValue]
  unfold gap
  constructor
  · intro h
    exact ⟨(v-p)+(p-v), by omega⟩
  · rintro ⟨d, hd, hv, hp⟩
    omega

theorem shmuel_by_reversal (v p : Nat) :
    sixth «shmuel-(amora)» v p ↔ sixth rav v p ∨ sixth rav p v := by
  rw [eitherBase, byValue, byValue]
  unfold gap
  omega

theorem exclusive_bases (v p : Nat) :
    ¬ (sixth rav v p ∧ sixth rav p v) := by
  rw [byValue, byValue]
  unfold gap
  omega

theorem shmuel_only (v p : Nat) :
    (sixth «shmuel-(amora)» v p ∧ ¬ sixth rav v p) ↔
    ∃ d : Nat, 0 < d ∧ p = 6*d ∧ (v = 5*d ∨ v = 7*d) := by
  rw [shmuel_by_reversal, ← rav_family]
  exact ⟨fun h => h.1.resolve_left h.2,
    fun h => ⟨Or.inr h, fun hv => exclusive_bases v p ⟨hv, h⟩⟩⟩

/-- The two new cases have opposite outcomes using the value denominator. -/
theorem disagreement_direction (v p : Nat)
    (hs : sixth «shmuel-(amora)» v p) (hr : ¬ sixth rav v p) :
    (v < p ∧ v < 6 * gap v p) ∨ (p < v ∧ 6 * gap v p < v) := by
  rw [eitherBase] at hs
  rw [byValue] at hr
  omega

theorem shmuel_four_pairs (v p d : Nat) (hd : 0 < d) :
    (sixth «shmuel-(amora)» v p ∧ gap v p = d) ↔
      (v = 6*d ∧ (p = 5*d ∨ p = 7*d)) ∨
      (p = 6*d ∧ (v = 5*d ∨ v = 7*d)) := by
  rw [eitherBase]
  unfold gap
  omega

/-- SOURCE: 49b:5–6,10–13. The Gemara's counter-readings take the
twenty-four ma'a as the value. The two finite time limits apply to the
injured buyer under Rav Naḥman's interpretation. We encode only the
implication used in that argument, restricted to a disparity. -/
inductive Lod where
  | sages | tarfon

def Lod.speaker : Lod → Option Person
  | .sages => none
  | .tarfon => some «rabbi-tarfon»

def Lod.amount : Lod → Nat
  | .sages => 4
  | .tarfon => 8

def finiteLimit (interpreter : Person) (v p : Nat) : Prop :=
  interpreter = «rav-nachman-b-yaakov» ∧ v < p

theorem unique_buyer_price (v p d : Nat) :
    (gap v p = d ∧ finiteLimit «rav-nachman-b-yaakov» v p) ↔
    0 < d ∧ p = v+d := by
  simp only [finiteLimit, gap, true_and]
  omega

theorem sages_reading (p : Nat) :
    (sixth rav 24 p ∧ finiteLimit «rav-nachman-b-yaakov» 24 p) ↔ p = 28 := by
  rw [byValue]
  simp only [finiteLimit, gap, true_and]
  omega

theorem tarfon_reading (r : Lod) (h : r.speaker = some «rabbi-tarfon») (p : Nat) :
    (gap 24 p = r.amount ∧ finiteLimit «rav-nachman-b-yaakov» 24 p) ↔ p = 32 := by
  cases r with
  | sages => contradiction
  | tarfon => rw [unique_buyer_price]; simp [Lod.amount]

/-- A value-based counter-reading suffices to defeat the proposed proof
from the figures alone. It does not settle the dispute with Shmuel. -/
theorem sages_ambiguous :
    sixth «shmuel-(amora)» 20 24 ∧ ¬ sixth rav 20 24 ∧
    sixth «shmuel-(amora)» 24 28 ∧ sixth rav 24 28 ∧
    gap 20 24 = gap 24 28 := by
  simp only [eitherBase, byValue, gap]
  decide

/-! SOURCE: 50b:8–9. Rava and Rabbi Natan give the same three-way
division. Model an eligible claim made in time. The caller supplies
the positive comparison base. Do not attribute either denominator
to Rava, or decide the seller's deadline from this passage. -/

inductive Result where
  | keep | repay (amount : Nat) | cancel
  deriving DecidableEq

def outcome (base d : Nat) : Result :=
  if 6*d < base then .keep else if 6*d = base then .repay d else .cancel

/-- DISPUTE: Rabbi Yehuda HaNasi gives the injured seller a choice in
the exact-sixth case. Scope his relation to that case alone. -/
def permits (speaker : Person) (base d : Nat) (result : Result) : Prop :=
  0 < base ∧ (((speaker = rava ∨ speaker = «rabbi-natan-habavli») ∧
    result = outcome base d) ∨
    (speaker = rabi ∧ 6*d = base ∧ (result = .repay d ∨ result = .cancel)))

private theorem rava_rule (b d : Nat) (r : Result) :
    permits rava b d r ↔ 0 < b ∧ r = outcome b d := by
  have h : rava ≠ rabi := by decide
  simp [permits, h]

theorem natan_iff_rava (b d : Nat) (r : Result) :
    permits «rabbi-natan-habavli» b d r ↔ permits rava b d r := by
  have h : «rabbi-natan-habavli» ≠ rabi := by decide
  rw [rava_rule]
  simp [permits, h]

theorem seller_choice (b d : Nat) (hb : 0 < b) (exactGap : 6*d = b) (r : Result) :
    (permits rabi b d r ∧ ¬ permits «rabbi-natan-habavli» b d r) ↔ r = .cancel := by
  have ha : rabi ≠ rava := by decide
  have hn : rabi ≠ «rabbi-natan-habavli» := by decide
  rw [natan_iff_rava, rava_rule]
  simp [permits, ha, hn, hb, outcome, exactGap]
  cases r <;> simp

theorem restored_value (v p b d : Nat)
    (h : permits rava b (gap v p) (.repay d)) :
    (v < p ∧ p - d = v ∧ d ≤ p) ∨ (p < v ∧ p + d = v) := by
  rw [rava_rule] at h
  unfold outcome gap at h
  split at h <;> try contradiction
  all_goals try split at h
  all_goals simp at h
  omega

theorem indivisible_base (b : Nat) (hb : 0 < b) :
    (∃ d, permits rava b d (.repay d)) ↔ b % 6 = 0 := by
  constructor
  · rintro ⟨d,h⟩
    rw [rava_rule] at h
    unfold outcome at h
    split at h <;> simp_all
    omega
  · intro h
    refine ⟨b/6, ?_⟩
    rw [rava_rule]
    have he : 6 * (b / 6) = b := by omega
    simp [hb, outcome, he]

end Talmud.Price
