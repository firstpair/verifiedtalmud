import VerifiedTalmud.Catalog
/-! 40b:2–5. Model the bread case with two features of a blessing: whether it names the item and whether its formula is established. Compare the two replies to the proposed identification of disputes. -/
namespace Talmud.GeneralBlessing
open Catalog

def reply (speaker : Person) (named fixed : Prop) :=
  (speaker = «rav-huna» ∧ named) ∨ (speaker = «rabbi-yochanan-b-napacha» ∧ fixed)

theorem contrast (n f : Prop) :
    (reply «rav-huna» n f ↔ reply «rabbi-yochanan-b-napacha» n f) ↔ (n ↔ f) := by
  have d : «rav-huna» ≠ «rabbi-yochanan-b-napacha» := by decide
  simp [reply,d,Ne.symm d]

theorem reversed : reply «rav-huna» True False ∧ ¬ reply «rabbi-yochanan-b-napacha» True False ∧
    reply «rabbi-yochanan-b-napacha» False True ∧ ¬ reply «rav-huna» False True := by
  unfold reply
  decide

end Talmud.GeneralBlessing
