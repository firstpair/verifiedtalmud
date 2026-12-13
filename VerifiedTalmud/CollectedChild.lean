import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Bava Batra 3:1:7. Simon, brother of Judah bar Zavdi, transmits Rav's distinction between testimony before and after collection.
MODEL: Count the two parents as separate witnesses and hold other evidence absent unless specified.
-/
namespace Talmud.CollectedChild
open Catalog

def passes (report : Person) (collected : Bool) (father mother : Prop) :=
  report = «rebbi-simon-the-brother-of-rebbi-jehudah1» ∧
    (if collected then father ∧ mother else father ∨ mother)

theorem changes (f m : Prop) :
    (passes «rebbi-simon-the-brother-of-rebbi-jehudah1» false f m ∧
    ¬ passes «rebbi-simon-the-brother-of-rebbi-jehudah1» true f m) ↔
      ((f ∧ ¬m) ∨ (m ∧ ¬f)) := by
  simp [passes]; grind

theorem stable (f m : Prop) :
    (∀ b, passes «rebbi-simon-the-brother-of-rebbi-jehudah1» b f m) ↔ f ∧ m := by
  constructor
  · intro h; simpa [passes] using h true
  · intro h b; cases b <;> simp [passes,h]

end Talmud.CollectedChild
