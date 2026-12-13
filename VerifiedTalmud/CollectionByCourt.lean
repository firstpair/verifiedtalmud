import VerifiedTalmud.Catalog
/-! 61b:16. DISPUTE compelled recovery. Do not infer broader permissibility or voluntary restitution. -/
namespace Talmud.CollectionByCourt
open Catalog

def recover (p : Person) (fixed : Prop) := p = «rabbi-elazar-b-pedat» ∧ fixed

theorem distinguish (f : Prop) : (recover «rabbi-elazar-b-pedat» f ↔ recover «rabbi-yochanan-b-napacha» f) ↔ ¬ f := by
  have h : «rabbi-yochanan-b-napacha» ≠ «rabbi-elazar-b-pedat» := by decide
  simp [recover,h]

theorem identify (p : Person) (f : Prop) (h : recover p f) :
    p = «rabbi-elazar-b-pedat» ∧ ¬ recover «rabbi-yochanan-b-napacha» f := by
  have n : «rabbi-yochanan-b-napacha» ≠ «rabbi-elazar-b-pedat» := by decide
  exact ⟨h.1,fun e => n e.1⟩

theorem ambiguity : ¬ recover «rabbi-elazar-b-pedat» False ∧ ¬ recover «rabbi-yochanan-b-napacha» True := by
  have n : «rabbi-yochanan-b-napacha» ≠ «rabbi-elazar-b-pedat» := by decide
  simp [recover,n]

end Talmud.CollectionByCourt
