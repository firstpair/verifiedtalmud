import VerifiedTalmud.Catalog

namespace Talmud.ReturnableTransfer
open Catalog

/- SOURCE: Kiddushin 6b:10–14.
MODELING: Compare Rava’s initially reported rulings with Ashi’s correction, itself also reported in Rava’s name. Assume return fulfilled. Separate validity from the prohibition on arranging the teruma transfer. -/

def effective (p : Person) (revised teruma betrothal : Prop) :=
 p=rava ∧ ((revised ∧ ¬betrothal) ∨ (¬revised ∧ teruma))

theorem adds (t b : Prop) : effective rava True t b ∧ ¬effective rava False t b ↔ ¬t ∧ ¬b := by
  unfold effective at *
  grind

theorem same (t b : Prop) (h : ¬(t ∧ b)) : (effective rava True t b ↔ effective rava False t b) ↔ t ∨ b := by
  unfold effective at *
  grind

end Talmud.ReturnableTransfer
