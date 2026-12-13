import VerifiedTalmud.Catalog

namespace Talmud.NazirHair
open Catalog

/- SOURCE: Jerusalem Talmud Nazir 6:8:1.
MODELING: Only the second dispute, about the handling of hair. Compare purity with impurity and local with outside shaving. True denotes shaving in purity. The first opinion here is anonymous. -/

def sendHair (p : Option Person) (pureState outside : Prop) :=
  pureState ∨ (p=some «rabbi-meir» ∧ ¬outside)

theorem gap (s o : Prop) :
    (sendHair (some «rabbi-meir») s o ∧ ¬sendHair none s o) ↔ ¬s ∧ ¬o := by
  unfold sendHair
  grind

theorem placeMatters (s : Prop) :
    (sendHair (some «rabbi-meir») s False ↔ sendHair (some «rabbi-meir») s True) ↔ s := by
  simp [sendHair]

theorem stable (o : Prop) :
    (∀ s, sendHair (some «rabbi-meir») s o ↔ sendHair none s o) ↔ o := by
  constructor
  · intro h
    simpa [sendHair] using h False
  · unfold sendHair
    grind

end Talmud.NazirHair
