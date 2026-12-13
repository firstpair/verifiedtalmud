import VerifiedTalmud.Catalog

namespace Talmud.EstateHorizon
open Catalog

/- SOURCE: Bava Batra 139b:7–9.
MODELING: Measure support in complete months for both groups at a fixed rate, with one common horizon to majority. Hebrew paragraph six is the chapter closing, omitted in English. -/

def qualifies (p : Person) months (horizon : Nat) :=
 (p=rav ∧ (12≤months)) ∨ (p=«rabbi-yochanan-b-napacha» ∧ (horizon≤months))

theorem contrast months (horizon : Nat) : qualifies rav months horizon ∧ ¬qualifies «rabbi-yochanan-b-napacha» months horizon ↔ 12≤months ∧ months<horizon := by
  have ne : rav ≠ «rabbi-yochanan-b-napacha» := by decide
  unfold qualifies; grind

theorem intersection months (horizon : Nat) : qualifies «rabbi-yochanan-b-napacha» months horizon ∧ ¬qualifies rav months horizon ↔ horizon≤months ∧ months<12 := by
  have ne : rav ≠ «rabbi-yochanan-b-napacha» := by decide
  unfold qualifies; grind

end Talmud.EstateHorizon
