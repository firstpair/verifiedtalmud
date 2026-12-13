import VerifiedTalmud.Catalog
/-! 8:4:1–2. Model the parental conditions only, with all other requirements left aside. -/
namespace Talmud.ParentsConsent
open Catalog

def gate (p : Person) (f m suitable : Bool) := f && m && (decide (p = «rabbi-yochanan-b-napacha») || (decide (p = «rabbi-yehudah-b-ilai») && suitable))
theorem unilateral (s : Bool) : gate «rabbi-yehudah-b-ilai» true false s = false ∧ gate «rabbi-yochanan-b-napacha» false true s = false ∧
    gate «rabbi-yehudah-b-ilai» false true s = false ∧ gate «rabbi-yochanan-b-napacha» true false s = false := by cases s <;> decide
theorem contrast (f m s : Bool) : gate «rabbi-yehudah-b-ilai» f m s ≠ gate «rabbi-yochanan-b-napacha» f m s ↔ f = true ∧ m = true ∧ s = false := by
  cases f <;> cases m <;> cases s <;> decide

end Talmud.ParentsConsent
