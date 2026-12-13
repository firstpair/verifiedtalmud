import VerifiedTalmud.Catalog

namespace Talmud.DiagonalNiches
open Catalog

/- SOURCE: Bava Batra 101b:5–6.
MODELING: Use the text’s seven-fifths diagonal approximation for Huna son of Joshua’s proposal and the English explanation’s unit widths and intervening spaces. This is the arithmetic of the stated objection. -/

def fits (proposal : Person) (side count : Nat) :=
  proposal=«rav-huna-b-r-yehoshua» ∧ 5*(count+(count-1))≤7*side

theorem capacity (n : Nat) : fits «rav-huna-b-r-yehoshua» 8 n ↔ n≤6 := by
  simp [fits]; omega

theorem minimum (s : Nat) : fits «rav-huna-b-r-yehoshua» s 8 ↔ 11≤s := by
  simp [fits]; omega

end Talmud.DiagonalNiches
