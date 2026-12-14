import VerifiedTalmud.Catalog

namespace Talmud.HandfulCombinations
open Catalog
set_option autoImplicit false

def reading (p : Person) (v r a : Prop) := p=«yehudah-b-hiyya» ∧ ((a ↔ v ∨ r))

theorem omission (v r a : Prop) (h : reading «yehudah-b-hiyya» v r a) : (¬a ↔ ¬v ∧ ¬r) := by
  unfold reading at *
  grind

theorem independence : reading «yehudah-b-hiyya» True False True ∧ reading «yehudah-b-hiyya» False True True ∧ ¬reading «yehudah-b-hiyya» False False True := by
  unfold reading at *
  grind

end Talmud.HandfulCombinations
