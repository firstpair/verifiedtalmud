import VerifiedTalmud.Catalog

/-!
SOURCE: Bava Batra 10a:5. Turnus Rufus distinguishes obedience and disobedience.
MODEL: test whether the unfavorable analogy rules out a present command
to feed. Separate inferred disapproval from the social classification.
-/
namespace Talmud.CharityParables
open Catalog

def analogy (speaker : Person) (obedient duty : Prop) :=
  speaker = «turnus-rufus» ∧ (¬obedient → ¬duty)

def reply (speaker : Person) (applies duty : Prop) :=
  speaker = «rabbi-akiva» ∧ (applies → duty)

theorem compatibility (o a : Prop) :
    (∃ d, analogy «turnus-rufus» o d ∧ reply «rabbi-akiva» a d) ↔ a → o := by
  constructor
  · rintro ⟨_,h,j⟩
    unfold analogy at h
    unfold reply at j
    grind
  · exact fun h => ⟨a,⟨rfl,fun n e => n (h e)⟩,⟨rfl,id⟩⟩

theorem present (d : Prop) (h : reply «rabbi-akiva» True d) :
    ¬analogy «turnus-rufus» False d ∧ d := by
  exact ⟨fun w => w.2 id (h.2 trivial),h.2 trivial⟩


end Talmud.CharityParables
