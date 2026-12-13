import VerifiedTalmud.Catalog
/-! 4:2:3. Account of Abbahu in the name of Yohanan, restricted to the speech forms discussed. -/
namespace Talmud.VowOffices
open Catalog

inductive Office where | husband | sage deriving DecidableEq
inductive Formula where | annul | void | noVow | noOath deriving DecidableEq
def appropriate : Formula → Office
  | .annul | .void => .husband
  | .noVow | .noOath => .sage
def works (reporter teacher : Person) (o : Office) (f : Formula) :=
  reporter = «rabbi-abahu» ∧ teacher = «rabbi-yochanan-b-napacha» ∧ appropriate f = o
theorem unique (f : Formula) (a b : Office) (h : works «rabbi-abahu» «rabbi-yochanan-b-napacha» a f) (k : works «rabbi-abahu» «rabbi-yochanan-b-napacha» b f) :
    a = b := h.2.2.symm.trans k.2.2
theorem divide (f : Formula) : works «rabbi-abahu» «rabbi-yochanan-b-napacha» .husband f ↔ ¬ works «rabbi-abahu» «rabbi-yochanan-b-napacha» .sage f := by
  cases f <;> simp [works,appropriate]
theorem distinction (a : Office) : ∃ f g, f ≠ g ∧ works «rabbi-abahu» «rabbi-yochanan-b-napacha» a f ∧ works «rabbi-abahu» «rabbi-yochanan-b-napacha» a g := by
  cases a
  · exact ⟨.annul,.void,by simp [works,appropriate]⟩
  · exact ⟨.noVow,.noOath,by simp [works,appropriate]⟩

end Talmud.VowOffices
