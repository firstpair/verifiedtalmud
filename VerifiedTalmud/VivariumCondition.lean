import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Beitzah 3:1:2. Samuel brother of Berekhiah gives a criterion for whether catching is still required. The discussion distinguishes permission from liability.
MODEL: Eliminate the intermediate catching condition. The first predicate says trapping equipment is required. Liability is left outside the model.
-/
namespace Talmud.VivariumCondition
open Catalog

def account (report : Person) (needs further allowed : Prop) :=
  report = «rebbi-samuel-the-brother-of-rebbi-berekhiah» ∧
    (needs ↔ further) ∧ (allowed ↔ ¬ further)

theorem eliminate (n a : Prop) :
    (∃ f, account «rebbi-samuel-the-brother-of-rebbi-berekhiah» n f a) ↔ (a ↔ ¬n) := by
  constructor
  · rintro ⟨_,_,h,p⟩; grind
  · intro h; exact ⟨n,rfl,Iff.rfl,h⟩

theorem variation (n m a : Prop)
    (h : ∃ f, account «rebbi-samuel-the-brother-of-rebbi-berekhiah» n f a)
    (k : ∃ f, account «rebbi-samuel-the-brother-of-rebbi-berekhiah» m f a) :
    n ↔ m := by
  rw [eliminate] at h k
  grind

end Talmud.VivariumCondition
