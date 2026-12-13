import VerifiedTalmud.Catalog
/-! 3:3:1–2. DISPUTE Isolate the payment for soiling clothing from any undisputed amount. No conclusion is drawn about other disputed kinds of damage. -/
namespace Talmud.WaterDamageItems
open Catalog

def total (p : Person) (base clothing : Nat) := base + if p = «rav-huna» then clothing else 0

theorem difference (base c : Nat) : total «rav-huna» base c - total «rav» base c = c := by
  have e : «rav» ≠ «rav-huna» := by decide
  simp [total,e]

theorem agree (base c : Nat) : total «rav-huna» base c = total «rav» base c ↔ c = 0 := by
  have e : «rav» ≠ «rav-huna» := by decide
  simp [total,e]

theorem recover (a b c d : Nat)
    (h : total «rav-huna» a c = total «rav-huna» b d) (k : total «rav» a c = total «rav» b d) :
    a = b ∧ c = d := by
  have e : «rav» ≠ «rav-huna» := by decide
  simp [total,e] at h k
  omega

end Talmud.WaterDamageItems
