import VerifiedTalmud.Catalog

namespace Talmud.VesselPosture
open Catalog

/- SOURCE: Bava Kamma 16a:12–14.
MODELING: Model Eleazar’s crouching distinction and the proposed alternate side-contact explanation. The latter is a possibility used to block an inference. -/

def explained (p : Person) (small side : Prop) := p=«rabbi-elazar-b-pedat» ∧ (small ∨ side)

theorem inferSmall (s a : Prop) (h : explained «rabbi-elazar-b-pedat» s a) (k : ¬a) : s := by
  unfold explained at *
  grind

theorem ambiguous : explained «rabbi-elazar-b-pedat» True True ∧ explained «rabbi-elazar-b-pedat» False True := by
  unfold explained at *
  grind

end Talmud.VesselPosture
