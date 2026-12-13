import VerifiedTalmud.DinaiNames

namespace Talmud.DinaiWitness
open Catalog

/- SOURCE: Jerusalem Talmud Sotah 9:8:1–2.
MODELING: Jerusalem spells the primary name אלעזר rather than the Babylonian אליעזר. Use the shared second designation and epithet to link the parallel reports under the existing Dinai record. Do not silently normalize the proper names. -/

def yerushalmi (p : Person) (s : List String) : Prop :=
 p=«eliezer-ben-dinai» ∧ (s=["אלעזר","בן","דינאי"] ∨ s=DinaiNames.otherName ∨ s=DinaiNames.epithet)

theorem primaryDifference : yerushalmi «eliezer-ben-dinai» ["אלעזר","בן","דינאי"] ∧ ¬DinaiNames.refers ["אלעזר","בן","דינאי"] «eliezer-ben-dinai» := by
  unfold yerushalmi DinaiNames.refers DinaiNames.primaryName DinaiNames.otherName DinaiNames.epithet
  decide

theorem shared (s : List String) : yerushalmi «eliezer-ben-dinai» s ∧ DinaiNames.refers s «eliezer-ben-dinai» ↔ s=DinaiNames.otherName ∨ s=DinaiNames.epithet := by
  unfold yerushalmi DinaiNames.refers
  have ne : ["אלעזר","בן","דינאי"] ≠ DinaiNames.primaryName := by decide
  grind

end Talmud.DinaiWitness
