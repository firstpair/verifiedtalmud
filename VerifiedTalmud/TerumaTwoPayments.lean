import VerifiedTalmud.Catalog
/-! 90a:3. Impure repayment for pure teruma. Separate effectiveness of first payment from an order to pay again. -/
namespace Talmud.TerumaTwoPayments
open Catalog

def first (reporter authority : Person) (intent : Bool) :=
  reporter = «sumkhos» ∧ authority = «rabbi-meir» ∧ intent = false
def sages (_intent : Bool) := (true,true)
theorem dissent (b : Bool) :
    ((sages b).1 = true ∧ ¬ first «sumkhos» «rabbi-meir» b) ↔ b = true := by cases b <;> simp [first,sages]
theorem further : ∃ b, first «sumkhos» «rabbi-meir» b ∧ (sages b).1 = true ∧ (sages b).2 = true := by
  exact ⟨false,by simp [first,sages]⟩

end Talmud.TerumaTwoPayments
