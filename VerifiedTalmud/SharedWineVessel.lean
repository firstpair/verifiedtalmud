import VerifiedTalmud.Catalog
/-! 71a:13–15. Interpret the first opinion by Rav’s condition and test Rava’s contrast. -/
namespace Talmud.SharedWineVessel
open Catalog

def enough (p : Person) (bothWine oneVessel : Bool) :=
  p = «rav» ∧ bothWine = true ∧ oneVessel = true
theorem contrast (one : Bool) : (enough «rav» true one ∧ ¬ enough «rav» false false) ↔ one = true := by
  simp [enough]
theorem indistinct (b : Bool) : ¬ enough «rav» b false := by simp [enough]
def explains (p : Person) (one : Bool) := p = «rava» ∧ (enough «rav» true one ↔ ¬ enough «rav» false false)
theorem support (one : Bool) : explains «rava» one ↔ enough «rav» true one := by simp [explains,enough]

end Talmud.SharedWineVessel
