import VerifiedTalmud.Catalog
/-! 67b:14. Formal comparison of the two examples attributed to Rav Zutra, restricted to the purposeless acts in the reader. No ruling on other actions or other fuels. -/
namespace Talmud.LampCases
open Catalog

inductive Fuel | oil | naphtha
open Fuel
def listed (p : Person) (f : Fuel) (covered : Bool) :=
  p = «rav-zutra1» ∧ (f = oil ∧ covered = true ∨ f = naphtha ∧ covered = false)
def other : Fuel → Fuel | oil => naphtha | naphtha => oil
theorem symmetry (f : Fuel) (c : Bool) : listed «rav-zutra1» (other f) (!c) ↔ listed «rav-zutra1» f c := by
  cases f <;> cases c <;> simp [listed,other]
theorem separates (f : Fuel) (c : Bool) : listed «rav-zutra1» f c ↔ ¬listed «rav-zutra1» (other f) c := by
  cases f <;> cases c <;> simp [listed,other]
theorem uniqueAction (f : Fuel) (c d : Bool) (x : listed «rav-zutra1» f c) (y : listed «rav-zutra1» f d) : c = d := by
  cases f <;> simp_all [listed]

end Talmud.LampCases
