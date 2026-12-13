import VerifiedTalmud.Catalog

/-!
SOURCE: Nazir 55b:1. The response uses a fifty-day vow with twenty days already observed and thirty left for growth.
MODEL: Generalize the arithmetic with at least thirty days remaining. The speaker is a pronoun in this unit. Do not count intervening days.
-/
namespace Talmud.FiftyDayContinuity
open Catalog

def viable (term elapsed left : Nat) := elapsed+left=term ∧ left≥30

theorem criterion (t e : Nat) :
    (∃ l, viable t e l) ↔ e+30≤t := by
  constructor
  · rintro ⟨l,x,y⟩
    omega
  · intro h
    exact ⟨t-e,by unfold viable <;> omega⟩

theorem boundary (e l : Nat) :
    viable 50 e l ∧ e≥20 ↔ e=20 ∧ l=30 := by
  simp [viable] at * <;> grind

/-!
SOURCE: Nazir 55b:2. Rami bar Ḥama introduces two concurrent uncertainties. Only the opening of his objection occurs here.
MODEL: Model two binary unresolved statuses as independent possibilities. Known positives count together with unknowns to bound actual positives. No ruling inferred from the continuation.
-/
def test (v : Person) (knownPositive unknown actual : Nat) := v=«rami-b-hama» ∧ knownPositive+unknown≤2 ∧ knownPositive≤actual ∧ actual≤knownPositive+unknown

theorem extraCriterion (p u : Nat) :
    test «rami-b-hama» p u 0 ∧ test «rami-b-hama» p u 2 ↔ p=0 ∧ u=2 := by
  simp [test] at * <;> grind

theorem extraBoundary (p u : Nat) (h : p+u≤2) :
    (∀ a b, test «rami-b-hama» p u a → test «rami-b-hama» p u b → a=b) ↔ u=0 := by
  constructor
  · intro k
    have x := k p (p+u) ⟨rfl,by omega⟩ ⟨rfl,by omega⟩
    omega
  · intro k a b l m
    simp [test] at * <;> omega

end Talmud.FiftyDayContinuity
