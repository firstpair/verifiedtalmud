import VerifiedTalmud.Catalog
/-! SOURCE Tamid 32a:10. The elders appeal to their agreement in answering Alexander’s questions. MODELING Compare two elders on a specified set of questions. A score can be inferred from agreement only under an additional condition on what determines the score. -/
namespace Talmud.EldersAgreement
open Catalog

def agree (asker : Person) (asked : Nat → Prop) (f g : Nat → Bool) :=
  asker = «alexander» ∧ ∀ n, asked n → f n = g n
def depends (asked : Nat → Prop) (score : (Nat → Bool) → Nat) :=
  ∀ f g, (∀ n, asked n → f n = g n) → score f = score g
theorem transfer (q : Nat → Prop) (f g : Nat → Bool) (score : (Nat → Bool) → Nat)
    (h : agree «alexander» q f g) (d : depends q score) : score f = score g := d f g h.2
theorem unasked (q : Nat → Prop) (k : Nat) (h : ¬q k) :
    ∃ f g, agree «alexander» q f g ∧ f k ≠ g k := by
  refine ⟨fun _ => false,fun i => decide (i = k),⟨rfl,?_⟩,by simp⟩
  intro n hn
  have ne : n ≠ k := fun e => h (e ▸ hn)
  simp [ne]
theorem coverage (q : Nat → Prop) :
    (∀ f g, agree «alexander» q f g → f = g) ↔ ∀ n, q n := by
  constructor
  · intro full n
    apply Classical.byContradiction
    intro miss
    obtain ⟨f,g,h,d⟩ := unasked q n miss
    exact d (congrFun (full f g h) n)
  · exact fun all _ _ h => funext (fun n => h.2 n (all n))
theorem oneQuestion : ∃ f g, agree «alexander» (· = 0) f g ∧ f 1 ≠ g 1 :=
  unasked _ 1 (by decide)

end Talmud.EldersAgreement
