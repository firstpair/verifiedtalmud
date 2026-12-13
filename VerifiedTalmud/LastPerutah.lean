import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Bava Metzia 1:5:1,4. The divorced woman's find stays hers, including while
maintenance continues according to Yosana's report of Aha.
MODEL: positive debt in perutot, separate upkeep and payments to principal.
No compounding, contractual variation or setoff against a find is assumed.
-/

namespace Talmud.LastPerutah
open Catalog

def upkeep (source : Person) (principal paid : Nat) :=
  source = «rebbi-yosana» ∧ paid < principal

def keepsFind (divorced : Prop) := divorced

theorem decisivePayment (k paid next : Nat) :
    (upkeep «rebbi-yosana» k paid ∧ ¬upkeep «rebbi-yosana» k (paid+next)) ↔
      0 < k-paid ∧ k-paid ≤ next := by
  simp [upkeep]
  omega

theorem singleCoin (k paid : Nat) :
    (upkeep «rebbi-yosana» k paid ∧ ¬upkeep «rebbi-yosana» k (paid+1)) ↔
      paid+1 = k := by
  simp [upkeep]
  omega

theorem cannotPredictFind (k paid : Nat) (unpaid : paid < k) :
    ¬ ∃ test : Prop → Prop,
      (test True ↔ keepsFind False) ∧
      (test (upkeep «rebbi-yosana» k paid) ↔ keepsFind True) := by
  simp [upkeep, unpaid, keepsFind]

theorem earliestCessation (k : Nat) (p : Nat → Nat)
    (monotone : ∀ i j, i ≤ j → p i ≤ p j) (t : Nat) :
    ((∀ i, i ≤ t → upkeep «rebbi-yosana» k (p i)) ∧
     (∀ i, t < i → ¬upkeep «rebbi-yosana» k (p i))) ↔
    p t < k ∧ k ≤ p (t+1) := by
  simp only [upkeep, true_and, Nat.not_lt]
  constructor
  · exact fun h => ⟨h.1 t (Nat.le_refl _), h.2 (t+1) (Nat.lt_succ_self _)⟩
  · intro h
    exact ⟨fun i hi => Nat.lt_of_le_of_lt (monotone i t hi) h.1,
      fun i hi => Nat.le_trans h.2 (monotone (t+1) i hi)⟩

theorem totalInsufficient (k : Nat) (pos : k > 0) :
    ∃ earlier later : Nat, earlier + later = k ∧
      upkeep «rebbi-yosana» k earlier ∧ ¬upkeep «rebbi-yosana» k later ∧
      ¬upkeep «rebbi-yosana» k (earlier + later) := by
  exact ⟨0,k, by omega, ⟨rfl, pos⟩, by simp [upkeep], by simp [upkeep]⟩

end Talmud.LastPerutah
