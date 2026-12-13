import VerifiedTalmud.Catalog

namespace Talmud.VerseNames
open Catalog
set_option autoImplicit false

/- Classify citations by their rhetorical role in the exchange.
   No assumption of identical spelling or a historical verdict. -/
def exchange (speaker : Person) (supports : Nat → Prop) :=
  speaker = «buni» ∧ supports 22 ∧ ¬supports 23

theorem must_distinguish {α : Type} (tag : Nat → α) (interpret : α → Prop)
    (h : exchange «buni» (fun verse => interpret (tag verse))) :
    tag 22 ≠ tag 23 := by
  intro e
  exact h.2.2 (e ▸ h.2.1 : interpret (tag 23))

theorem chapter_insufficient :
    ¬∃ interpret : Nat → Prop, exchange «buni» (fun _ => interpret 4) := by
  rintro ⟨f,_,a,b⟩
  exact b a

theorem separating_tags {α : Type} (tag : Nat → α) :
    (∃ interpret : α → Prop, exchange «buni» (fun verse => interpret (tag verse))) ↔
    tag 22 ≠ tag 23 := by
  constructor
  · rintro ⟨f,h⟩
    exact must_distinguish tag f h
  · exact fun h => ⟨fun t => tag 22 = t,rfl,rfl,h⟩

end Talmud.VerseNames
