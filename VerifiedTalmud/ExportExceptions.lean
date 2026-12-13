import VerifiedTalmud.Catalog

namespace Talmud.ExportExceptions
open Catalog

/- SOURCE: Bava Batra 90b:10.
MODELING: Compare the two independent exceptions for staple exports. Read the closing permission of Rabbi as addressing the Syria clause. Leave Judah ben Beteira's generation unspecified. -/

def product (wine : Prop) (staple : Prop) := ¬staple ∨ wine

def destination (p : Person) (syria : Prop) (staple : Prop) := p=rabi ∧ (¬staple ∨ syria)

theorem syriaAlone (wine : Prop) (syria : Prop) (staple : Prop) : destination rabi syria staple ∧ ¬product wine staple ↔ staple ∧ syria ∧ ¬wine := by
  unfold product destination at *
  grind

theorem agreementOnStaples (wine : Prop) (syria : Prop) (staple : Prop) : staple → ((product wine staple ↔ destination rabi syria staple) ↔ (wine ↔ syria)) := by
  unfold product destination at *
  grind

end Talmud.ExportExceptions
