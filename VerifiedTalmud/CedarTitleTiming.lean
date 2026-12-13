import VerifiedTalmud.Catalog

/-!
SOURCE: Bava Batra 83b:2. Rabbi grants the existing intervening cedar. The Gemara already assigns later growth to the new owner of the ground.
MODEL: Within the three-tree purchase compare the full answer with title by later growth alone. Growth at sale counts as existing.
-/
namespace Talmud.CedarTitleTiming
open Catalog

def test (v : Person) (includeOld : Prop) (sale growth : Nat) := v=«rabi» ∧ (sale<growth ∨ growth≤sale ∧ includeOld)

theorem criterion (s g : Nat) :
    test «rabi» True s g ∧ ¬test «rabi» False s g ↔ g≤s := by
  simp [test] at * <;> grind

theorem boundary (s g : Nat) :
    (∀ b : Prop, test «rabi» b s g) ↔ s<g := by
  constructor
  · intro h
    simpa [test] using h False
  · intro h b
    simp [test,h]

end Talmud.CedarTitleTiming
