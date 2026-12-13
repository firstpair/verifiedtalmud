import VerifiedTalmud.Catalog
/-! 6b:2. Jewish donor only. Contrast the initial interpretation with Yohanan’s distinction of purposes. -/
namespace Talmud.ServiceLamp
open Catalog

def mayChange (p : Person) (mitzva : Bool) := p = «rabbi-yochanan-b-napacha» ∧ mitzva = true
theorem separate (m : Bool) : (mayChange «rabbi-yochanan-b-napacha» m ∧ ¬ mayChange «rabbi-chiyya-b-abba» m) ↔ m = true := by
  have h : «rabbi-chiyya-b-abba» ≠ «rabbi-yochanan-b-napacha» := by decide
  simp [mayChange,h]
theorem agree (m : Bool) : (mayChange «rabbi-yochanan-b-napacha» m ↔ mayChange «rabbi-chiyya-b-abba» m) ↔ m = false := by
  have h : «rabbi-chiyya-b-abba» ≠ «rabbi-yochanan-b-napacha» := by decide
  simp [mayChange,h]

end Talmud.ServiceLamp
