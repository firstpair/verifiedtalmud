import VerifiedTalmud.Catalog
/-! SOURCE Chullin 119b:15–19,22–24. DISPUTE Use the initial answer concerning a single hair. MODELING Hold the flesh threshold and location fixed. Do not infer a handle from a case that could involve a protective covering. -/
namespace Talmud.BoneAndHair
open Catalog

inductive Link where | bone | hair
open Link
def handle (p : Person) (l : Link) := (p = «rabbi-shimon-b-lakish» ∧ l = bone) ∨ p = «rabbi-yochanan-b-napacha»
def route (p : Person) (l : Link) (cover : Prop) := handle p l ∨ cover
theorem isolated (l : Link) : handle «rabbi-yochanan-b-napacha» l ∧ ¬handle «rabbi-shimon-b-lakish» l ↔ l = hair := by
  cases l <;> simp [handle,show «rabbi-shimon-b-lakish» ≠ «rabbi-yochanan-b-napacha» by decide]
theorem alternative (l : Link) (c : Prop) :
    route «rabbi-yochanan-b-napacha» l c ∧ ¬route «rabbi-shimon-b-lakish» l c ↔ l = hair ∧ ¬c := by
  cases l <;> simp [route,handle,show «rabbi-shimon-b-lakish» ≠ «rabbi-yochanan-b-napacha» by decide]
theorem counter : route «rabbi-shimon-b-lakish» hair True ∧ ¬handle «rabbi-shimon-b-lakish» hair := by
  simp [route,handle,show «rabbi-shimon-b-lakish» ≠ «rabbi-yochanan-b-napacha» by decide]

end Talmud.BoneAndHair
