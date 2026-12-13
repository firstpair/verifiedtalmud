import VerifiedTalmud.Catalog

/-!
SOURCE: Shabbat 83b:2. Hama bar Guria's dilemma is transmitted with two alternative scopes.
MODEL: A verdict is a function from ease of reassembly to attached status. The two formulations impose different constraints and do not answer the open case.
-/
namespace Talmud.DetachedParts
open Catalog

def version (asker : Person) (first : Bool) (f : Bool → Prop) :=
  asker = «rav-hama-b-gurya» ∧ if first then f true else ¬ f false

theorem common (f : Bool → Prop) :
    (∀ v, version «rav-hama-b-gurya» v f) ↔ ∀ b, f b ↔ b = true := by
  simp [version, Bool.forall_bool]

theorem firstOpen (p : Prop) :
    ∃ f, version «rav-hama-b-gurya» true f ∧ (f false ↔ p) := by
  exact ⟨fun b => b = true ∨ p, by simp [version]⟩

theorem secondOpen (p : Prop) :
    ∃ f, version «rav-hama-b-gurya» false f ∧ (f true ↔ p) := by
  exact ⟨fun b => b = true ∧ p, by simp [version]⟩

end Talmud.DetachedParts
