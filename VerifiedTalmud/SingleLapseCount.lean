import VerifiedTalmud.Catalog

namespace Talmud.SingleLapseCount
open Catalog

/- SOURCE: Keritot 15b:21–24.
MODELING: For the five pieces during one lapse compare the anonymous baraita's single count for one offering with its separate count for five offerings, reading the elliptical חייב with the English. Yose son of Yehuda keeps a single count even for five. Preserve the contrast with misuse across five pots in the one-offering case. -/

def common (manyOfferings : Prop) (count : Nat) := (manyOfferings ∧ count=5) ∨ (¬manyOfferings ∧ count=1)

def dissent (p : Person) (count : Nat) := p = «rabbi-yose-b-yehudah» ∧ count=1

def misuse (potsCount : Nat) := potsCount=5

theorem locatingTheDisagreement (manyOfferings : Prop) (count : Nat) : (common manyOfferings count ∨ dissent «rabbi-yose-b-yehudah» count) → (¬(common manyOfferings count ↔ dissent «rabbi-yose-b-yehudah» count) ↔ manyOfferings) := by
  unfold common dissent at *
  grind

theorem limitsOfThePotsAnalogy (potsCount : Nat) (count : Nat) : misuse potsCount → (common False count ∨ dissent «rabbi-yose-b-yehudah» count) → count+4=potsCount := by
  unfold common dissent misuse at *
  grind

end Talmud.SingleLapseCount
