import VerifiedTalmud.Catalog

namespace Talmud.RainAndYears
open Catalog

/- SOURCE: Moed Katan 28a:13–14.
MODELING: Rava contrasts two equally successful prayers for rain. Test the inference that this shared observable alone determines lifespan. No broader claim about causation or fate follows. -/

def years (p : Person) := if p=«rav-chisda» then 92 else if p=«rabbah-b-nachmani» then 40 else 0
def rain (p : Person) := decide (p=«rav-chisda» ∨ p=«rabbah-b-nachmani»)

theorem impossible (f : Bool → Nat) : ¬(f (rain «rav-chisda») = years «rav-chisda» ∧ f (rain «rabbah-b-nachmani») = years «rabbah-b-nachmani») := by
  have h : «rabbah-b-nachmani» ≠ «rav-chisda» := by decide
  simp [rain,years,h] <;> omega

theorem errorBound (e : Nat) : (∃ n : Nat, years «rav-chisda» ≤ n+e ∧ n≤years «rav-chisda»+e ∧ years «rabbah-b-nachmani» ≤ n+e ∧ n≤years «rabbah-b-nachmani»+e) ↔ 26≤e := by
  have h : «rabbah-b-nachmani» ≠ «rav-chisda» := by decide
  simp [years,h]
  constructor
  · rintro ⟨n,h⟩; omega
  · intro h; exact ⟨66, by omega⟩

end Talmud.RainAndYears
