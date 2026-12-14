import VerifiedTalmud.Catalog

namespace Talmud.OngoingVoiceReading
open Catalog
set_option autoImplicit false

def interpretation (p : Person) (v s c : Prop) := p=«rebbi-samuel-b-immi» ∧ (v ∧ (s → (c ↔ v)))

theorem bridge (v s c : Prop) (x : interpretation «rebbi-samuel-b-immi» v s c) (h : ¬c) : ¬s ∧ interpretation «rebbi-samuel-b-immi» v False True := by
  unfold interpretation at *
  grind

theorem needed (s : Prop) : (interpretation «rebbi-samuel-b-immi» True s False ∨ ¬(interpretation «rebbi-samuel-b-immi» True s True)) ↔ ¬s := by
  unfold interpretation at *
  grind

end Talmud.OngoingVoiceReading
