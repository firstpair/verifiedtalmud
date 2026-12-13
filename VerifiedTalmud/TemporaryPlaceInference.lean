import VerifiedTalmud.Catalog

namespace Talmud.TemporaryPlaceInference
open Catalog

/- SOURCE: Berakhot 23b:3–5.
MODELING: Rav Sheshet's argument takes fixed-place permission to entail temporary permission. Test the attempted objection only when the reported contrast is about tefillin. -/

def inference (p : Person) (fixed : Prop) (temp : Prop) := p=«rav-sheshet» ∧ (fixed → temp)

def contrast (fixed : Prop) (temp : Prop) (topic : Prop) := topic → fixed ∧ ¬temp

theorem forcedChangeOfSubject (fixed : Prop) (temp : Prop) (topic : Prop) : inference «rav-sheshet» fixed temp → contrast fixed temp topic → ¬topic := by
  unfold inference contrast at *
  grind

theorem whatTheAlternativeRepairs (fixed : Prop) (temp : Prop) (topic : Prop) : ¬topic → contrast fixed temp topic ∧ (¬inference «rav-sheshet» fixed temp ↔ fixed ∧ ¬temp) := by
  unfold inference contrast at *
  grind

end Talmud.TemporaryPlaceInference
