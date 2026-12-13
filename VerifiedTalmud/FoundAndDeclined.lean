import VerifiedTalmud.Catalog

namespace Talmud.FoundAndDeclined
open Catalog

/- SOURCE: Jerusalem Talmud Shekalim 7:2:12.
MODELING: Use Rabbi Jonah's reported wish followed by finding and declining. Distinguish that observation from the question about publication raised by Rabbi Mana. -/

def conduct (p : Person) (finds : Prop) (takes : Prop) (wishes : Prop) := p=«rabbi-yonah» ∧ wishes ∧ finds ∧ ¬takes

def wishRule (finds : Prop) (takes : Prop) (wishes : Prop) := wishes ∧ finds → takes

def noticeRule (announces : Prop) (finds : Prop) (takes : Prop) := announces ∧ finds → takes

theorem wishCounterexample (finds : Prop) (takes : Prop) (wishes : Prop) : conduct «rabbi-yonah» finds takes wishes → ¬wishRule finds takes wishes := by
  unfold conduct wishRule at *
  grind

theorem separateNotification (announces : Prop) (finds : Prop) (takes : Prop) (wishes : Prop) : conduct «rabbi-yonah» finds takes wishes → (noticeRule announces finds takes ↔ ¬announces) := by
  unfold conduct noticeRule at *
  grind

end Talmud.FoundAndDeclined
