import VerifiedTalmud.Catalog

namespace Talmud.CedarBeamLimit
open Catalog

/- SOURCE: Sukkah 17b:14.
MODELING: Model the two views in the cited whole-roof case. Measure in whole handbreadths. -/

def meir (p : Person) (valid : Prop) := p=«rabbi-meir» ∧ ¬valid

def judah (p : Person) (width : Nat) (valid : Prop) := p=«rabbi-yehudah-b-ilai» ∧ (valid ↔ width<4)

theorem agreementRange (width : Nat) (valid : Prop) : (meir «rabbi-meir» valid ↔ judah «rabbi-yehudah-b-ilai» width valid) ↔ 4≤width := by
  unfold meir judah at *
  grind

theorem firstAgreement (width : Nat) (valid : Prop) : ¬(meir «rabbi-meir» valid ↔ judah «rabbi-yehudah-b-ilai» width valid) → ∀ n : Nat, ((meir «rabbi-meir» valid ↔ judah «rabbi-yehudah-b-ilai» (width+n) valid) ↔ 4-width≤n) := by
  unfold meir judah at *
  grind

end Talmud.CedarBeamLimit
