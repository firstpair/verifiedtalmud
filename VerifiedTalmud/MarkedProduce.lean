import VerifiedTalmud.Catalog

namespace Talmud.MarkedProduce
open Catalog

/- SOURCE: Jerusalem Talmud Beitzah 4:7:1.
MODELING: In the specified sabbatical-year case assume a declaration naming both endpoints also indicates a starting place. Distinguish a physical mark from stating the endpoint. -/

def ready (p : Option Person) (start stop mark : Prop) :=
  start ∧ (p=some Person.eliezer ∨ (stop ∧ mark))

theorem gap (a b c : Prop) : (ready (some Person.eliezer) a b c ∧ ¬ready none a b c) ↔ a ∧ (¬b ∨ ¬c) := by
  unfold ready at *
  grind

theorem close (a b : Prop) : (ready (some Person.eliezer) a b False ∧ ¬ready none a b False ∧ ready none a b True) ↔ a ∧ b := by
  unfold ready at *
  grind

end Talmud.MarkedProduce
