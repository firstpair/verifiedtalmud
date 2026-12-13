import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Sotah 3:1:5. Abba bar Mamal asks about the omer. The argument via the suspected wife's offering is challenged at its starting premise.
MODEL: Compare a transfer rule with independent evidence. The opening Simeon and subsequent Samuel are left unresolved.
-/
namespace Talmud.BarleyTransfer
open Catalog

def transfer (asker : Person) (source target : Prop) :=
  asker = «rebbi-abba-b-rebbi-mamal» ∧ (source → target)

theorem needsSource (s : Prop) :
    (∀ t, transfer «rebbi-abba-b-rebbi-mamal» s t → t) ↔ s := by
  constructor
  · intro h
    apply Classical.byContradiction
    intro hn
    exact h False ⟨rfl,hn⟩
  · intro h t ht; exact ht.2 h

theorem reverseNotForced :
    ¬ ∀ s t, transfer «rebbi-abba-b-rebbi-mamal» s t → t → s := by
  intro h
  exact h False True ⟨rfl,fun _ => trivial⟩ trivial

end Talmud.BarleyTransfer
