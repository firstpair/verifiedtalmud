import VerifiedTalmud.Catalog

/-!
SOURCE: Megillah 5b:1-2. Abba bar Zavda corrects the report about Rabbi’s proposal to a year when the fast had already been deferred.
MODEL: Compare the broad and corrected proposals as reported. The Sages accepted neither.
-/
namespace Talmud.PostponedFastReport
open Catalog

def test (v : Person) (broad : Prop) (ordinary postponed omitted : Nat) := v=«rabi» ∧ (broad ∧ omitted=ordinary+postponed ∨ ¬broad ∧ omitted=postponed)

theorem criterion (o p a b : Nat) (_h : test «rabi» True o p a) (_k : test «rabi» False o p b) :
    a=b ↔ o=0 := by
  simp [test] at * <;> grind

theorem boundary (o p a b : Nat) (_h : test «rabi» True o p a) (_k : test «rabi» False o p b) :
    o=a-b ∧ p=b := by
  simp [test] at * <;> grind

end Talmud.PostponedFastReport
