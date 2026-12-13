import VerifiedTalmud.Catalog

namespace Talmud.EvidenceRoute
open Catalog

/- SOURCE: Bava Metzia 83a:5–8.
MODELING: Rava’s market and wine examples supply two grounds for expecting evidence under Issi’s rule. Use a positive flag for public notoriety as in the four hundred pitchers case. No numeric cutoff is inferred. -/

def enough (p : Person) (seen proof oath : Prop) :=
  p=«issi-b-yehudah» ∧ ((seen ∧ proof) ∨ (¬seen ∧ oath))
def application (p : Person) (crowd publicCase proof oath : Prop) :=
  p=rava ∧ enough «issi-b-yehudah» (crowd ∨ publicCase) proof oath

theorem both (pr o : Prop) : (∀ s : Prop, enough «issi-b-yehudah» s pr o) ↔ pr ∧ o := by
  constructor
  · intro h; have a := h True; have b := h False; unfold enough at *; grind
  · unfold enough; grind

theorem switch (c : Prop) : (application rava c False False True ∧ ¬application rava c True False True) ↔ ¬c := by
  unfold application enough; grind

end Talmud.EvidenceRoute
