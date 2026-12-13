import VerifiedTalmud.Catalog

namespace Talmud.SpeechForms
open Catalog

/- SOURCE: Makkot 11a:1–2.
MODELING: Model the response by separating forms of speech. Do not universalize the earlier proposal to every cognate. Use the two contrasted readings as a binary test. -/

def distinction (direct : Prop) (gentleForm : Prop) (harsh : Prop) := (direct → harsh) ∧ (gentleForm → ¬harsh)

def universal (direct : Prop) (gentleForm : Prop) (harsh : Prop) := direct ∨ gentleForm → harsh

theorem costOfUniversalization (direct : Prop) (gentleForm : Prop) (harsh : Prop) : distinction direct gentleForm harsh → (universal direct gentleForm harsh ↔ ¬gentleForm) := by
  unfold distinction universal at *
  grind

theorem recoveringTheReading (direct : Prop) (gentleForm : Prop) (harsh : Prop) : distinction direct gentleForm harsh → direct ∨ gentleForm → (harsh ↔ direct) ∧ (¬harsh ↔ gentleForm) := by
  unfold distinction at *
  grind

end Talmud.SpeechForms
