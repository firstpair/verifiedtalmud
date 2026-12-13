import VerifiedTalmud.Catalog

namespace Talmud.SidonSeller
open Catalog
set_option autoImplicit false

/- Represent the ordinary seller and the special Sidon case as two
   contexts. Do not infer a general permission for all returnees. -/
inductive Item where | scroll | tefillin | mezuzah

def reports (speaker : Person) (allows : Bool → Item → Prop) :=
  speaker = «rabbi-hama-b-r-hanina» ∧ ∀ x, ¬allows false x ∧ allows true x

theorem items_insufficient (f : Bool → Item → Prop)
    (h : reports «rabbi-hama-b-r-hanina» f) :
    ¬∃ byItem : Item → Prop, ∀ c x, f c x ↔ byItem x := by
  rintro ⟨g,hg⟩
  exact (h.2 .scroll).1 ((hg false .scroll).mpr ((hg true .scroll).mp (h.2 .scroll).2))

theorem separating_context {α : Type} (tag : Bool → α) :
    (∃ rule : α → Item → Prop, reports «rabbi-hama-b-r-hanina» (fun c => rule (tag c)))
      ↔ tag false ≠ tag true := by
  constructor
  · rintro ⟨f,_,h⟩ e
    have a := h .mezuzah
    simp [e] at a
  · exact fun h => ⟨fun a _ => a = tag true,rfl,fun _ => ⟨h,rfl⟩⟩

end Talmud.SidonSeller
