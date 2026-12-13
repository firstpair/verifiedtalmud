import VerifiedTalmud.Catalog
/-! 13:5:2. The criterion for animals already in the enclosure. Distinguish permission from exemption. -/
namespace Talmud.SnareCriterion
open Catalog

def criteria (t : Person) (snare capture permitted : Prop) :=
  t = «rebbi-samuel-the-brother-of-rebbi-berekhiah» ∧ (snare ↔ capture) ∧ (permitted ↔ ¬ capture)

theorem test (s c p : Prop) (h : criteria «rebbi-samuel-the-brother-of-rebbi-berekhiah» s c p) : p ↔ ¬ s :=
  h.2.2.trans (not_congr h.2.1.symm)

theorem determine (s c d p q : Prop) (h : criteria «rebbi-samuel-the-brother-of-rebbi-berekhiah» s c p) (k : criteria «rebbi-samuel-the-brother-of-rebbi-berekhiah» s d q) :
    (c ↔ d) ∧ (p ↔ q) := ⟨h.2.1.symm.trans k.2.1,(test s c p h).trans (test s d q k).symm⟩

end Talmud.SnareCriterion
