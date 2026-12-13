import VerifiedTalmud.Catalog

namespace Talmud.ValleyEnds
open Catalog

/- SOURCE: Eruvin 7a:12–15.
MODELING: Restrict Rav's report to streets and valleys. A mixed pair is treated like two valleys. Encode whether the stricter dispute applies, not its resolution. -/

def test (p : Person) (streetA : Prop) (streetB : Prop) (disputed : Prop) := p=rav ∧ (disputed ↔ streetA ∧ streetB)

theorem replacingOneEnd (streetB : Prop) (disputed : Prop) : test rav True streetB disputed → (¬test rav False streetB disputed ↔ streetB) := by
  unfold test at *
  grind

theorem orientationIrrelevant (streetA : Prop) (streetB : Prop) (disputed : Prop) : test rav streetA streetB disputed → ¬(streetA ↔ streetB) → test rav streetB streetA disputed ∧ test rav False False disputed := by
  unfold test at *
  grind

end Talmud.ValleyEnds
