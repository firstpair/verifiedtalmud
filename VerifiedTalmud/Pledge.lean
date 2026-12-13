import VerifiedTalmud.Catalog

namespace Talmud.Pledge
open Catalog

/- SOURCE: Jerusalem Shevuot 6:8:1. One sela is four dinars
and the shekel in these examples is two. The Hebrew second
response is שלשה דינרים, three dinars. The English prints
"three šeqel". These examples dispute value at a fixed loan.

MODELING: isolate partial admission of the net claim. No rule
for oath assignment, minimum monetary claims or other exceptions
is inferred. Each claimant seeks the positive balance on one side. -/
inductive Side where | lender | borrower
open Side

def balance (loan value : Nat) : Side → Nat
  | lender => loan - value
  | borrower => value - loan

def partialClaim (s : Side) (loan asserted conceded : Nat) :=
  0 < balance loan conceded s ∧ balance loan conceded s < balance loan asserted s

theorem strict_between (s : Side) (loan asserted conceded : Nat) :
    partialClaim s loan asserted conceded ↔
      match s with
      | lender => asserted < conceded ∧ conceded < loan
      | borrower => loan < conceded ∧ conceded < asserted := by
  cases s <;> simp [partialClaim,balance] <;> omega

theorem no_two_sided_admission (loan a b x : Nat) :
    ¬ (partialClaim lender loan a x ∧ partialClaim borrower loan b x) := by
  rw [strict_between,strict_between]
  dsimp
  omega

theorem four_examples :
    ¬ partialClaim lender 4 2 4 ∧ partialClaim lender 4 2 3 ∧
    ¬ partialClaim borrower 4 8 4 ∧ partialClaim borrower 4 8 5 := by
  unfold partialClaim balance
  decide

theorem unique_intermediate (value : Nat) :
    partialClaim lender 4 2 value ↔ value = 3 := by
  rw [strict_between]
  dsimp
  omega

/- SOURCE: 6:8:2–3. Now valuation is agreed but the amount
lent is disputed. Compare the two answers only on an established
pledge, at an agreed value covering the loan asserted. Shmuel's
linen case does not establish such prior possession. -/
inductive Holding where | pledged | justTaken
  deriving DecidableEq
open Holding

def coveredClaim (kind : Holding) (claim conceded value : Nat) :=
  kind = pledged ∧ conceded < claim ∧ claim ≤ value

def credits (authority : Person) (kind : Holding) (claim conceded value : Nat) :=
  authority = «rabbi-yochanan-b-napacha» ∧ coveredClaim kind claim conceded value

def demandsWitnesses (kind : Holding) (claim conceded value : Nat) :=
  kind = pledged ∧ value = claim ∧ conceded < claim

theorem market_conflict (claim conceded : Nat) (h : conceded < claim) :
    credits «rabbi-yochanan-b-napacha» pledged claim conceded claim ∧
    demandsWitnesses pledged claim conceded claim ∧ claim - conceded > 0 := by
  simp [credits, coveredClaim, demandsWitnesses,h]
  omega

theorem exact_disputed_dinar (n : Nat) :
    (credits «rabbi-yochanan-b-napacha» pledged 2 n 2 ∧
      demandsWitnesses pledged 2 n 2 ∧ 0 < n) ↔ n = 1 := by
  simp [credits, coveredClaim, demandsWitnesses]
  omega

def returnCloth (authority : Person) (kind : Holding) :=
  authority = «shmuel-(amora)» ∧ kind = justTaken

theorem disjoint_contexts (kind : Holding) (claim conceded value : Nat)
    (h : returnCloth «shmuel-(amora)» kind) :
    ¬ credits «rabbi-yochanan-b-napacha» kind claim conceded value ∧
    ¬ demandsWitnesses kind claim conceded value := by
  simp [credits, coveredClaim, demandsWitnesses, h.2]

theorem cannot_infer_alignment :
    ∃ a b : Holding → Prop,
      (∀ k, returnCloth «shmuel-(amora)» k → ¬ a k ∧ ¬ b k) ∧
      (∀ k, a k ↔ credits «rabbi-yochanan-b-napacha» k 2 1 2) ∧
      a pledged ∧ ¬ b pledged := by
  refine ⟨fun k => k = pledged,fun _ => False,?_,?_,rfl,id⟩
  · intro k h
    simp [h.2]
  · simp [credits, coveredClaim]

end Talmud.Pledge
