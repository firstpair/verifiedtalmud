import VerifiedTalmud.Catalog

/-!
SOURCE: Berakhot 32a:24. Eleazar presents Moses contrasting the passing heavens and earth with the eternal guarantor of the oath.
MODEL: Test only the proposed dependence of the oath on the endurance of its guarantor, giving the finite alternative an unspecified endpoint.
-/
namespace Talmud.MosesOathAnchor
open Catalog

def test (v : Person) (speaker : Person) (eternal : Prop) (endTime now : Nat) := v=«rabbi-elazar-b-pedat» ∧ speaker=«moses» ∧ (eternal ∨ now<endTime)

theorem criterion (e t : Nat) :
    test «rabbi-elazar-b-pedat» «moses» True e t ∧ ¬test «rabbi-elazar-b-pedat» «moses» False e t ↔ e≤t := by
  simp [test,«rabbi-elazar-b-pedat»,«moses»] at * <;> grind

theorem boundary (b : Prop) (e : Nat) :
    (∀ t, test «rabbi-elazar-b-pedat» «moses» b e t) ↔ b := by
  constructor
  · intro h
    simpa [test] using h e
  · intro h t
    simp [test,h]

end Talmud.MosesOathAnchor
