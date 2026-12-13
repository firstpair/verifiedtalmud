import VerifiedTalmud.Catalog

namespace Talmud.TenderedHalf
open Catalog

/- SOURCE: Bava Metzia 4a:12–17.
MODELING: Compare the ordinary partial-admission oath under Hiyya’s and Sheshet’s analyses. A complete immediate tender of the admitted portion removes it from the live claim on Sheshet’s account. Leave the garment ordinance separate. -/

def oath (p : Person) (claim admission : Nat) (tender : Prop) :=
 0<admission ∧ admission<claim ∧ (¬tender ∨ p=«rabbi-chiyya»)

theorem gap (c a : Nat) (t : Prop) : oath «rabbi-chiyya» c a t ∧ ¬oath «rav-sheshet» c a t ↔ t ∧ 0<a ∧ a<c := by
  have ne : «rav-sheshet» ≠ «rabbi-chiyya» := by decide
  unfold oath; grind

theorem halfClaim (n : Nat) (h : 0<n) (t : Prop) : oath «rav-sheshet» (100*n) (50*n) t ↔ ¬t := by
  have ne : «rav-sheshet» ≠ «rabbi-chiyya» := by decide
  unfold oath; grind

end Talmud.TenderedHalf
