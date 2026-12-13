import VerifiedTalmud.Catalog

/-!
SOURCE: Shabbat 105b:3-6. The discussion successively excludes kinship, scholarly and upright standing and then presence at death under Shimon ben Elazar’s teaching.
MODEL: Treat these as four sufficient grounds for rending within the cases discussed. Isolate the last addition.
-/
namespace Talmud.RendingPresenceGround
open Catalog

def test (v : Person) (includePresence kin scholar upright present : Prop) := v=«rabbi-shimon-b-elazar» ∧ (kin ∨ scholar ∨ upright ∨ includePresence ∧ present)

theorem criterion (k s u p : Prop) :
    test «rabbi-shimon-b-elazar» True k s u p ∧ ¬test «rabbi-shimon-b-elazar» False k s u p ↔ p ∧ ¬k ∧ ¬s ∧ ¬u := by
  simp [test] at * <;> grind

theorem boundary (k s u : Prop) :
    (∀ p : Prop, test «rabbi-shimon-b-elazar» True k s u p) ↔ k ∨ s ∨ u := by
  constructor
  · intro h
    simpa [test] using h False
  · intro h p
    simp [test] at * <;> grind

end Talmud.RendingPresenceGround
