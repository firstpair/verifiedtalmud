import VerifiedTalmud.Catalog

namespace Talmud.TwoLexicalLinks
open Catalog

/- SOURCE: Jerusalem Talmud Sanhedrin 7:7:2.
MODELING: Isolate the structure of the scriptural derivations. The report from Abbahu uses two successive lexical bridges through qadesh, the parallel report a direct bridge through to'eva. Compare sufficiency of these paths alone. -/

def chain (p : Person) (firstLink : Prop) (secondLink : Prop) := p=«rabbi-abahu» ∧ firstLink ∧ secondLink

def supported (firstLink : Prop) (secondLink : Prop) (directLink : Prop) := (firstLink ∧ secondLink) ∨ directLink

theorem independentRoute (firstLink : Prop) (secondLink : Prop) (directLink : Prop) : supported firstLink secondLink directLink ∧ ¬chain «rabbi-abahu» firstLink secondLink ↔ directLink ∧ (¬firstLink ∨ ¬secondLink) := by
  unfold chain supported at *
  grind

theorem whenOneBridgeMatters (secondLink : Prop) (directLink : Prop) : ¬(supported True secondLink directLink ↔ supported False secondLink directLink) ↔ secondLink ∧ ¬directLink := by
  unfold supported at *
  grind

end Talmud.TwoLexicalLinks
