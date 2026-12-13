import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Beitzah 1:12:4. Abun infers a restriction on wearing from the restriction on sending, invoking permission to send anything suitable for use.
MODEL: Test whether wearing counts as use in the relevant sense. Do not decide the separate silver question.
-/
namespace Talmud.JewelryImplication
open Catalog

def bridge (v : Person) (wear use send : Prop) :=
  v=«rabbi-abun-jerusalem» ∧ (wear → use) ∧ (use → send)

theorem argument (w u s : Prop) (h : bridge «rabbi-abun-jerusalem» w u s)
    (bar : ¬s) : ¬ w ∧ ¬u := by
  exact ⟨fun a => bar (h.2.2 (h.2.1 a)), fun b => bar (h.2.2 b)⟩

theorem necessaryLink (u : Prop) :
    (¬bridge «rabbi-abun-jerusalem» True u False) ∧
    ((True → u) ∨ (u → False)) := by
  simp [bridge]; grind

theorem bothNeeded :
    (∃ u : Prop, (True → u) ∧ ¬ bridge «rabbi-abun-jerusalem» True u False) ∧
    (∃ u : Prop, (u → False) ∧ ¬ bridge «rabbi-abun-jerusalem» True u False) := by
  exact ⟨⟨True,id,(necessaryLink True).1⟩,⟨False,id,(necessaryLink False).1⟩⟩

end Talmud.JewelryImplication
