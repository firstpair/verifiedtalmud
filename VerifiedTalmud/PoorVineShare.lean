import VerifiedTalmud.Catalog

namespace Talmud.PoorVineShare
open Catalog

/- SOURCE: Jerusalem Talmud Peah 7:4:1–2.
MODELING: Use only the comparison between the owner’s share, a fixed sale, a partner and the poor. The comparison of Meir’s treatment with sale is supplied in brackets. The question about loss to an animal is not taken as resolved. -/

inductive Share where | own | sold | partner | poor
open Share
def permits (p : Person) (x : Share) :=
  x = own ∨ x = partner ∨ (x = poor ∧ p = «rabbi-yehudah-b-ilai»)

theorem disagreement (x : Share) :
    (permits «rabbi-yehudah-b-ilai» x ∧ ¬permits «rabbi-meir» x) ↔ x = poor := by
  have h : «rabbi-meir» ≠ «rabbi-yehudah-b-ilai» := by decide
  cases x <;> simp [permits,h]

theorem necessary (p : Person) :
    (permits p poor ↔ permits p partner) ↔ p = «rabbi-yehudah-b-ilai» := by
  simp [permits]

theorem noTitleOnly :
    ¬ ∃ f : Prop → Prop, ∀ x, f (x = own) ↔ permits «rabbi-meir» x := by
  rintro ⟨f,h⟩
  have a := h sold
  have b := h partner
  simp [permits] at a b
  contradiction

end Talmud.PoorVineShare
