import VerifiedTalmud.Catalog

/-!
SOURCE: Shabbat 156a:3. Levi son of Rav Huna bar Hiyya observes both preparation and feeding. His father cites Jeremiah bar Abba in Rav's name.
MODEL: Distinguish altered preparation from the separate feeding restriction. Apply the passage's change requirement to the combined episode.
-/
namespace Talmud.LeviFeeding
open Catalog

def preparation (report : Person) (changed : Prop) :=
  report = «rav-yirmeyah-b-abba» ∧ changed
def episode (observer : Person) (changed takes : Prop) :=
  observer = «levi-b-rav-huna-b-rav-chiya» ∧ preparation «rav-yirmeyah-b-abba» changed ∧ ¬ takes

theorem separate (c t : Prop) :
    (preparation «rav-yirmeyah-b-abba» c ∧ ¬ episode «levi-b-rav-huna-b-rav-chiya» c t) ↔
    c ∧ t := by
  simp [episode,preparation]; grind

theorem possible (c : Prop) :
    (∃ t, episode «levi-b-rav-huna-b-rav-chiya» c t) ↔ preparation «rav-yirmeyah-b-abba» c := by
  constructor
  · rintro ⟨_,_,h,_⟩; exact h
  · intro h; exact ⟨False,rfl,h,id⟩

end Talmud.LeviFeeding
