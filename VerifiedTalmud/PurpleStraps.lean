import VerifiedTalmud.Catalog

namespace Talmud.PurpleStraps
open Catalog

/- SOURCE: Menachot 35a:8.
MODELING: The son Horkenos and his father Eliezer are distinct. The reply uses the premise that witnessing the practice would have led to objection. Test what silence establishes under that assumption without inferring approval. -/

def episode (father son : Person) (seen wouldObject objected : Prop) :=
  father=Person.eliezer ∧ son=«horkenos» ∧ ¬objected ∧ (seen → wouldObject → objected)

theorem inference (s w o : Prop) (h : episode Person.eliezer «horkenos» s w o) :
    w → ¬s := by
  unfold episode at h
  grind

theorem force (w : Prop) :
    (∀ s o, episode Person.eliezer «horkenos» s w o → ¬s) ↔ w := by
  constructor
  · intro f
    have h := f True False
    simp [episode] at h
    exact h
  · intro h s o e
    exact inference s w o e h

theorem silence :
    ¬∃ f : Prop → Prop, ∀ s w o, episode Person.eliezer «horkenos» s w o → (f o ↔ w) := by
  rintro ⟨f,h⟩
  have a := h False True False (by simp [episode])
  have b := h False False False (by simp [episode])
  simp at a b
  contradiction

end Talmud.PurpleStraps
