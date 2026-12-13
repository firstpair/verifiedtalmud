import VerifiedTalmud.Catalog

namespace Talmud.WhisperedVersion
open Catalog

/- SOURCE: Berakhot 22a:16–17.
MODELING: Nahum to Akiva and Akiva to Ben Azzai are whispered transmissions. Keep Ben Azzai’s final delivery open. One version belongs to each of the two Yose reporters. The passage does not assign the versions individually. -/

def openVersion (reporter : Person) (assignment : Prop) :=
  (reporter = «rebbi-yose-b-rebbu-abun» ∧ assignment) ∨
  (reporter = «rabbi-yose-b-zevida» ∧ ¬assignment)
def whispered (p : Person) (publicLast : Prop) :=
  p = «nahum-of-gamzo» ∨ p = Person.akiva ∨ (p = «shimon-b-azzai» ∧ ¬publicLast)

theorem reverse (a : Prop) :
    openVersion «rebbi-yose-b-rebbu-abun» a ↔ ¬openVersion «rabbi-yose-b-zevida» a := by
  have ne : «rebbi-yose-b-rebbu-abun» ≠ «rabbi-yose-b-zevida» := by decide
  unfold openVersion
  grind

theorem stable (p : Person) :
    (∀ last, whispered p last) ↔ p = «nahum-of-gamzo» ∨ p = Person.akiva := by
  constructor
  · intro h
    simpa [whispered] using h True
  · unfold whispered
    grind

theorem decisive (a : Prop) :
    whispered «shimon-b-azzai» (openVersion «rebbi-yose-b-rebbu-abun» a) ↔
    openVersion «rabbi-yose-b-zevida» a := by
  have x : «shimon-b-azzai» ≠ «nahum-of-gamzo» := by decide
  have y : «shimon-b-azzai» ≠ Person.akiva := by decide
  simp [whispered,x,y,reverse]

end Talmud.WhisperedVersion
