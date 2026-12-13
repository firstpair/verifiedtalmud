import VerifiedTalmud.Catalog

/-!
SOURCE: Shevuot 43a:17–20, 43b:1–8. The oath in the first half
of the Mishnah and the effect of an implicit collateral arrangement.
MODELING: Compare claimed and admitted net amounts within one side
of a loan. Assume the other requirements for an oath are met.
Use four dinars per sela. Distinguish the initial reassignment from
Rav Ashi's order of two oaths. In the separate thousand-dinar case
use the English interpretation of "but not two" for the loss of one
of two handles. No general rule for arbitrary mixed collateral.
-/

namespace Talmud.LostCollateral
open Catalog

def partialDebt (loan claimedValue admittedValue : Nat) :=
  0 < loan-admittedValue ∧ loan-admittedValue < loan-claimedValue

def partialSurplus (loan claimedValue admittedValue : Nat) :=
  0 < admittedValue-loan ∧ admittedValue-loan < claimedValue-loan

theorem opposite_intervals (l c a : Nat) :
    (partialDebt l c a ↔ c < a ∧ a < l) ∧
    (partialSurplus l c a ↔ l < a ∧ a < c) := by
  unfold partialDebt partialSurplus
  omega

theorem exclusive (l c a : Nat) :
    ¬ (partialDebt l c a ∧ partialSurplus l c a) ∧
    ((partialDebt l c a ∨ partialSurplus l c a) ↔
      min l c < a ∧ a < max l c) := by
  unfold partialDebt partialSurplus
  omega

def firstClause (teacher : Person) (l c a : Nat) :=
  (teacher = «shmuel-(amora)» ∨ teacher = «rav-hiyya-b-rav» ∨
   teacher = «rabbi-yochanan-b-napacha») ∧ partialDebt l c a

theorem unique_response (a : Nat) :
    (firstClause «shmuel-(amora)» 4 2 a ∧ firstClause «rav-hiyya-b-rav» 4 2 a ∧
     firstClause «rabbi-yochanan-b-napacha» 4 2 a) ↔ a = 3 := by
  simp [firstClause, partialDebt]
  omega

theorem no_reassignment_needed (l c a : Nat) (h : partialSurplus l c a) :
    ¬ firstClause «rav-hiyya-b-rav» l c a := by
  simp [firstClause, partialDebt]
  unfold partialSurplus at h
  omega

/-- The first oath concerns possession, the second valuation. -/
inductive Act where
  | lenderValue | lenderPossession | debtorValue
  deriving DecidableEq
open Act

def order (sage : Person) (l c a : Nat) (acts : List Act) :=
  sage = «rav-ashi» ∧ partialDebt l c a ∧ acts = [lenderPossession, debtorValue]

theorem first_does_not_mean_only (l c a : Nat)
    (h : firstClause «rabbi-yochanan-b-napacha» l c a) :
    (∃ rest, order «rav-ashi» l c a (lenderPossession :: rest) ∧ debtorValue ∈ rest) ∧
    ¬ order «rav-ashi» l c a [lenderValue] := by
  exact ⟨⟨[debtorValue], ⟨rfl,h.2,rfl⟩,by simp⟩, by simp [order]⟩

def net (sage : Person) (explicitValue : Bool) (l v : Nat) : Nat :=
  if sage = «shmuel-(amora)» ∧ explicitValue = false then 0 else l-v

theorem explicit_needed (e : Bool) (l c a : Nat) :
    (0 < net «shmuel-(amora)» e l a ∧
       net «shmuel-(amora)» e l a < net «shmuel-(amora)» e l c) ↔
      e = true ∧ c < a ∧ a < l := by
  cases e <;> simp [net] <;> omega

/-- Only one handle of two lost, no explicit agreement. -/
def loss (sage : Person) (value cancelled : Nat) :=
  (sage = «shmuel-(amora)» ∧ cancelled = value) ∨
  (sage = «rav-nachman-b-yaakov» ∧ cancelled = 500)

theorem two_handles (v s n : Nat)
    (h : loss «shmuel-(amora)» v s) (g : loss «rav-nachman-b-yaakov» v n) :
    (s = n ↔ v = 500) ∧ (s < n ↔ v < 500) := by
  simp [loss, «shmuel-(amora)», «rav-nachman-b-yaakov»] at h g
  omega

theorem scope_change (v cancelled : Nat) (cheap : v < 500)
    (h : loss «shmuel-(amora)» v cancelled) :
    net «shmuel-(amora)» false 1000 v = 0 ∧
    1000-cancelled > 500 ∧ 1000-cancelled = net «shmuel-(amora)» true 1000 v := by
  simp [loss, «shmuel-(amora)», «rav-nachman-b-yaakov»] at h
  simp [net]
  omega

end Talmud.LostCollateral
