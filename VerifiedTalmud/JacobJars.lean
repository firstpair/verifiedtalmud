import VerifiedTalmud.Catalog

namespace Talmud.JacobJars
open Catalog

/- SOURCE: Chullin 91a:22.
MODELING: Model Eleazar’s account of Jacob’s small jars as a comparison of two options. Use abstract preference scores, with no cardinal valuation in the source. The general lesson about the righteous requires an extra premise. -/

def chose (reader subject : Person) (jars alternative : Nat) :=
 reader=«rabbi-elazar-b-pedat» ∧ subject=«jacob» ∧ jars>alternative

theorem translate (j a k : Nat) : chose «rabbi-elazar-b-pedat» «jacob» (j+k) (a+k) ↔ chose «rabbi-elazar-b-pedat» «jacob» j a := by
  unfold chose at *
  grind

theorem notUniversal : ∃ f : Person → Nat, chose «rabbi-elazar-b-pedat» «jacob» (f «jacob») 0 ∧ ¬(∀ p, f p>0) := by
  refine ⟨fun p => if p=«jacob» then 1 else 0, ?_, ?_⟩
  · simp [chose]
  · intro h; specialize h «rabbi-elazar-b-pedat»; have ne : «rabbi-elazar-b-pedat» ≠ «jacob» := by decide
    simp [ne] at h

end Talmud.JacobJars
