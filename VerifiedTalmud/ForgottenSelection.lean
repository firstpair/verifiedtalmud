import VerifiedTalmud.Catalog
/-! 6:8:1–4. DISTINCTION Choosing the large sheaves calls for another inspection. A mere reservation against the law has no such effect. -/
namespace Talmud.ForgottenSelection
open Catalog

inductive Mode where | ordinary | select | reserve deriving DecidableEq
def subject (p : Person) (m : Mode) (large : Bool) :=
  m ≠ .select ∨ (large = false ∧ p ≠ «rabbi-yonah»)

theorem selector (m : Mode) (g : Bool) :
    ¬subject «rabbi-yonah» m g ↔ m = .select := by simp [subject]

theorem bothSizes (g : Bool) : subject «rabbi-yonah» .reserve g ↔ subject «rabbi-yonah» .ordinary (!g) := by
  simp [subject]

end Talmud.ForgottenSelection
