import VerifiedTalmud.Catalog
/-! 18b:3–4. Model the two explicit limitations the Gemara rules out. The combined case is left unspecified. -/
namespace Talmud.ShmuelTwoLessons
open Catalog

inductive Lesson where | brothers | survival deriving DecidableEq
def addresses (p : Person) (l : Lesson) (two after : Bool) :=
  p = «shmuel-(amora)» ∧ (if l = .brothers then after = false else two = false)
theorem needed (two after : Bool) :
    (addresses «shmuel-(amora)» .brothers two after ∧ ¬ addresses «shmuel-(amora)» .survival two after) ↔
    two = true ∧ after = false := by
  cases two <;> cases after <;> simp [addresses]
theorem converse (two after : Bool) :
    (addresses «shmuel-(amora)» .survival two after ∧ ¬ addresses «shmuel-(amora)» .brothers two after) ↔
    after = true ∧ two = false := by
  cases two <;> cases after <;> simp [addresses]
theorem independence : ¬ (∀ t a, addresses «shmuel-(amora)» .brothers t a → addresses «shmuel-(amora)» .survival t a) ∧
    ¬ (∀ t a, addresses «shmuel-(amora)» .survival t a → addresses «shmuel-(amora)» .brothers t a) := by
  have h := (needed true false).mpr ⟨rfl,rfl⟩
  have g := (converse false true).mpr ⟨rfl,rfl⟩
  exact ⟨fun f => h.2 (f _ _ h.1),fun f => g.2 (f _ _ g.1)⟩

end Talmud.ShmuelTwoLessons
