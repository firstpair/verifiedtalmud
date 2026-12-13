import VerifiedTalmud.Catalog

/-!
SOURCE: Menachot 33a:2. Shmuel’s two-sheet restriction is reconciled with the baraita by reading it in terms of suitability for two posts.
MODEL: Fix the two-sheet case. Compare actual division with structural divisibility as readings of the baraita. Actual division presupposes capacity.
-/
namespace Talmud.DoorpostCapacity
open Catalog

def excluded (v : Option Person) (possible actual : Prop) :=
  if v=some «shmuel-(amora)» then possible else actual

theorem gap (p a : Prop) (h : a→p) :
    ¬(excluded (some «shmuel-(amora)») p a ↔ excluded none p a) ↔ p ∧ ¬a := by
  simp [excluded] <;> grind

theorem observation :
    ¬∃ f : Prop → Prop, ∀ p a, (a→p) → (excluded (some «shmuel-(amora)») p a ↔ f a) := by
  rintro ⟨f,h⟩; have a:=h True False (by simp); have b:=h False False (by simp); simp [excluded] at a b; grind

end Talmud.DoorpostCapacity
