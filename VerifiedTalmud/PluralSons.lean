import VerifiedTalmud.Catalog

/-!
SOURCE: Bava Batra 143b:6. Abaye adduces Dan. Rava questions the proper name reading, switches to Eliab. Rav Yosef supplies a further verse.
MODEL: test objections to a universal plurality condition, not the testator's actual intent.
-/
namespace Talmud.PluralSons
open Catalog

def witness (v : Person) (nameReading : Prop) (son : Person) :=
  (v = «abaye» ∧ son = «hushim» ∧ nameReading) ∨
  (v = «rava» ∧ son = «eliab»)

theorem survives (n : Prop) :
    (∀ son, witness «abaye» n son → son ≠ «eliab») ∧
    (∃ son, witness «rava» n son ∧ ¬ witness «abaye» n son) := by
  constructor
  · simp [witness,«abaye»,«rava»,«hushim»,«eliab»]
  · exact ⟨«eliab»,Or.inr ⟨rfl,rfl⟩,by simp [witness,«abaye»,«rava»,«hushim»,«eliab»]⟩

theorem dependence (n : Prop) :
    (∃ son, witness «abaye» n son) ↔ n := by
  simp [witness,«abaye»,«rava»]

theorem noUniversal (n : Prop) (plural : Person → Nat → Prop)
    (accept : ∀ son, witness «rava» n son → plural son 1) :
    ¬ ∀ son k, plural son k → 2 ≤ k := by
  intro h
  have := h «eliab» 1 (accept «eliab» (Or.inr ⟨rfl,rfl⟩))
  omega

end Talmud.PluralSons
