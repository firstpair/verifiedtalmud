import VerifiedTalmud.Catalog
/-! 55a:10–11. Separate Shmuel’s conclusion from a proposed neck-based test. The camel example tests the sufficiency of a general rule about neck differences. Do not infer zoology beyond the passage. -/
namespace Talmud.GooseComparison
open Catalog

def verdict (p : Person) (goose camel : Prop) := p = «shmuel-(amora)» ∧ goose ∧ ¬camel
def criterion (g c : Prop) := ∀ a b : Prop, (a → b) → (b → a) → (a → g) → (b → c)
theorem noUniform (g c : Prop) (h : verdict «shmuel-(amora)» g c) : ¬criterion g c :=
  fun test => h.2.2 (test True True id id (fun _ => h.2.1) trivial)
theorem difference (g c f d : Prop) (h : verdict «shmuel-(amora)» g c) (u : g ↔ f) (v : c ↔ d) : f ∧ ¬d :=
  ⟨u.mp h.2.1,fun hd => h.2.2 (v.mpr hd)⟩
theorem testable (g c : Prop) (h : verdict «shmuel-(amora)» g c) :
    ∃ f d : Prop, (g ↔ f) ∧ (c ↔ d) ∧ f ∧ ¬d :=
  ⟨True,False,iff_true_intro h.2.1,iff_false_intro h.2.2,trivial,id⟩

end Talmud.GooseComparison
