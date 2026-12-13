import VerifiedTalmud.Catalog
/-! 9a:11-9b:1. One of two explanations, represented as the scope of a reported practice. No claim that the report proves the occurrence of any historical event. -/
namespace Talmud.HouseOfDavidDocument
open Catalog

def practice (house reporter : Person) (goes writes : Prop) :=
  house = «king-david» ∧ reporter = «rabbi-yonatan» ∧ (goes → writes)
def transmits (a b : Person) := a = «rabbi-shmuel-b-nahmani» ∧ b = «rabbi-yonatan»

theorem report (goes writes : Prop) (h : practice «king-david» «rabbi-yonatan» goes writes) (hg : goes) :
    transmits «rabbi-shmuel-b-nahmani» «rabbi-yonatan» ∧ writes := by exact ⟨⟨rfl,rfl⟩, h.2.2 hg⟩

theorem scope  :
    practice «king-david» «rabbi-yonatan» False True ∧ practice «king-david» «rabbi-yonatan» False False := by exact ⟨⟨rfl,rfl,False.elim⟩,⟨rfl,rfl,False.elim⟩⟩

end Talmud.HouseOfDavidDocument
