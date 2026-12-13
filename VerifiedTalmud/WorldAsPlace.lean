import VerifiedTalmud.Catalog
/-! 3:13:2. Bracketed homily. The relation means providing a place, restricted to the two directions under discussion. -/
namespace Talmud.WorldAsPlace
open Catalog

def reading (t : Person) (place : Bool → Bool → Prop) :=
  (t = «rabbi-ammi» ∨ t = «rabbi-yose-b-chalafta») ∧ place true false ∧ ¬ place false true

theorem witnesses (p : Bool → Bool → Prop) : reading «rabbi-ammi» p ↔ reading «rabbi-yose-b-chalafta» p := by
  simp [reading]

theorem asymmetric (p : Bool → Bool → Prop) (h : reading «rabbi-yose-b-chalafta» p) :
    ¬ (∀ a b, p a b → p b a) := fun hs => h.2.2 (hs _ _ h.2.1)

end Talmud.WorldAsPlace
