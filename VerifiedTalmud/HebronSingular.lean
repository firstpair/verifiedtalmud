import VerifiedTalmud.Catalog

namespace Talmud.HebronSingular
open Catalog

/- SOURCE: Sotah 34b:7–8.
MODELING: Model the singular verb as exactly one visitor among the two named candidates. Rava identifies Caleb. The exclusion of Joshua follows the explanation concerning Moses, not singular grammar alone. -/

def singular (visit : Person → Prop) := ∃ x, visit x ∧ ∀ y, visit y → y = x
def interpretation (p : Person) (visit : Person → Prop) :=
  p = rava ∧ visit «caleb»

theorem separates (v : Person → Prop) (one : singular v) (h : interpretation rava v) :
    ¬ v «joshua» := by
  obtain ⟨x,_,u⟩ := one
  intro j
  have ne : «caleb» ≠ «joshua» := by decide
  exact ne ((u _ h.2).trans (u _ j).symm)

theorem recover (v : Person → Prop) (one : singular v)
    (either : ∀ x, v x → x = «caleb» ∨ x = «joshua») (prior : ¬ v «joshua») :
    interpretation rava v := by
  obtain ⟨x,hx,_⟩ := one
  rcases either x hx with h|h
  · exact ⟨rfl,h ▸ hx⟩
  · exact False.elim (prior (h ▸ hx))

theorem insufficient :
    ∃ v, singular v ∧ ¬ interpretation rava v := by
  refine ⟨fun x => x = «joshua», ⟨_,rfl,fun _ h => h⟩,fun h => ?_⟩
  exact (by decide : «caleb» ≠ «joshua») h.2

end Talmud.HebronSingular
