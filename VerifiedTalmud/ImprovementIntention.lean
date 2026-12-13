import VerifiedTalmud.Catalog

namespace Talmud.ImprovementIntention
open Catalog

/- SOURCE: Jerusalem Talmud Sheviit 3:4:6.
MODELING: Compare Judah and Rabban Simeon ben Gamliel in the stricter and more permissive extensions on intent. Ordinary is the underlying permission absent that intent. Leave the quantitative referent open. -/

def lenient (p : Person) (improve : Prop) (ordinary : Prop) := p=«rabbi-yehudah-b-ilai» ∧ (improve ∨ ordinary)

def strictCase (p : Person) (improve : Prop) (ordinary : Prop) := p=«rabban-shimon-b-gamliel-(ii)» ∧ ¬improve ∧ ordinary

theorem disputeTest (improve : Prop) (ordinary : Prop) : lenient «rabbi-yehudah-b-ilai» improve ordinary ∧ ¬strictCase «rabban-shimon-b-gamliel-(ii)» improve ordinary ↔ improve := by
  unfold lenient strictCase at *
  grind

theorem commonRefusal (improve : Prop) (ordinary : Prop) : ¬lenient «rabbi-yehudah-b-ilai» improve ordinary ∧ ¬strictCase «rabban-shimon-b-gamliel-(ii)» improve ordinary ↔ ¬ordinary ∧ ¬improve := by
  unfold lenient strictCase at *
  grind

end Talmud.ImprovementIntention
