import VerifiedTalmud.Catalog

/-!
SOURCE: Meilah 7b:7. Yohanan invokes Ulla to challenge the single-entity reading of two guarantees.
MODEL: The contested transfer of the no-descent rule is explicit. No extension beyond this argument.
-/
namespace Talmud.SingleEntityObjection
open Catalog

def transfer (a b : Person) (same applies descends : Prop) :=
  a=«rabbi-yochanan-b-napacha» ∧ b=«ulla» ∧ (same → applies) ∧ (applies → ¬descends)

theorem contradiction (s a : Prop) (h : transfer «rabbi-yochanan-b-napacha» «ulla» s a True) :
    ¬ s ∧ ¬ a := by
  simp [transfer] at h; grind

theorem dependency (s d : Prop) :
    (∃ a, transfer «rabbi-yochanan-b-napacha» «ulla» s a d) ↔ ¬(s ∧ d) := by
  constructor
  · rintro ⟨_,_,_,f,g⟩ ⟨hs,hd⟩; exact g (f hs) hd
  · intro h; exact ⟨s,rfl,rfl,id,fun hs hd => h ⟨hs,hd⟩⟩

end Talmud.SingleEntityObjection
