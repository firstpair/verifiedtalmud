import VerifiedTalmud.Catalog

/-!
SOURCE: Berakhot 6a:7. Abba Binyamin's necessary condition.
MODEL: formalize "only" as a one-way restriction. The English adds
"fully". No empirical judgment about prayers is made.
-/
namespace Talmud.PrayerPlace
open Catalog

variable {α : Type}
def restriction (speaker : Person) (heard synagogue : α → Prop) :=
  speaker = «abba-binyamin» ∧ ∀ x, heard x → synagogue x

theorem forcedNegative (s : α → Prop) (x : α) :
    (∀ h, restriction «abba-binyamin» h s → ¬h x) ↔ ¬s x := by
  constructor
  · exact fun q => q s ⟨rfl,fun _ => id⟩
  · exact fun n _ r v => n (r.2 x v)

theorem noConverse (s : α → Prop) (x : α) (here : s x) :
    ∃ h k, restriction «abba-binyamin» h s ∧ restriction «abba-binyamin» k s ∧
      h x ∧ ¬k x := by
  exact ⟨s,fun _ => False,⟨rfl,fun _ => id⟩,⟨rfl,fun _ => False.elim⟩,here,id⟩

theorem union (s a b : α → Prop) :
    restriction «abba-binyamin» (fun x => a x ∨ b x) s ↔
      restriction «abba-binyamin» a s ∧ restriction «abba-binyamin» b s := by
  unfold restriction
  grind

end Talmud.PrayerPlace
