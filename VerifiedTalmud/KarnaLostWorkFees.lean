import VerifiedTalmud.Catalog

/-!
SOURCE: Ketubot 105a:8-13. Karna’s payments are defended as evident compensation for work forgone, after equal payment alone is rejected.
MODEL: Among non-bribe fees distinguish compensation for interruption from payment for judging. Track validity and freedom from the stated criticism, with evidence relevant only to the latter.
-/
namespace Talmud.KarnaLostWorkFees
open Catalog

def test (v : Person) (c e j a : Prop) := v=«karna» ∧ ((j ↔ c) ∧ (a ↔ c ∧ e))

theorem criterion (c e j a : Prop) (h : test «karna» c e j a) :
    (j ∧ ¬a ↔ c ∧ ¬e) := by
  simp [test] at * <;> grind

theorem boundary (c e j a : Prop) (h : test «karna» c e j a) :
    (test «karna» c (¬e) j a ↔ ¬j) ∧ (a → j) := by
  simp [test] at * <;> grind

end Talmud.KarnaLostWorkFees
