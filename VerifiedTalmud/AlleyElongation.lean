import VerifiedTalmud.Catalog

namespace Talmud.AlleyElongation
open Catalog

/- SOURCE: Jerusalem Talmud Eruvin 1:1:19.
MODELING: Model only Rav's answer to Shmuel about excess length. Length and width are measured in arbitrary integral ticks, holding openings and other qualifications fixed. -/

def elongated (p : Person) (length : Nat) (width : Nat) := p=rav ∧ width<length

theorem leastExtension (length : Nat) (width : Nat) (added : Nat) : length≤width → (elongated rav (length+added) width ↔ width-length+1≤added) := by
  unfold elongated at *
  grind

theorem wideningMargin (length : Nat) (width : Nat) (added : Nat) : elongated rav length width → (elongated rav length (width+added) ↔ added<length-width) := by
  unfold elongated at *
  grind

end Talmud.AlleyElongation
