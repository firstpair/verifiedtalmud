import VerifiedTalmud.Catalog

namespace Talmud.ThreeDonors
open Catalog
set_option autoImplicit false

/-! The three offers are anonymous within the named group.
A role assignment is a possible reading, never a historical identification. -/
inductive Gift where | grain | condiments | wood
  deriving DecidableEq
def fits (give : Person → Gift) :=
  ∀ g, give «nakdimon» = g ∨ give «kalva-savua» = g ∨ give «tsitsit-hakesset» = g

theorem remaining_role (give : Person → Gift) (h : fits give)
    (a : give «nakdimon» ≠ .wood) (b : give «kalva-savua» ≠ .wood) :
    give «tsitsit-hakesset» = .wood := ((h .wood).resolve_left a).resolve_left b

theorem no_overlap (give : Person → Gift) (h : fits give) :
    give «nakdimon» ≠ give «kalva-savua» ∧
    give «kalva-savua» ≠ give «tsitsit-hakesset» ∧
    give «tsitsit-hakesset» ≠ give «nakdimon» := by
  have a := h .grain
  have b := h .condiments
  have c := h .wood
  grind

theorem every_wood_donor (p : Person)
    (h : p = «nakdimon» ∨ p = «kalva-savua» ∨ p = «tsitsit-hakesset») :
    ∃ give, fits give ∧ give p = .wood := by
  rcases h with rfl | rfl | rfl
  · refine ⟨fun x => if x = «nakdimon» then .wood else
          if x = «kalva-savua» then .grain else .condiments, ?_,rfl⟩
    intro g
    cases g <;> decide
  · refine ⟨fun x => if x = «kalva-savua» then .wood else
          if x = «nakdimon» then .grain else .condiments, ?_,rfl⟩
    intro g
    cases g <;> decide
  · refine ⟨fun x => if x = «tsitsit-hakesset» then .wood else
          if x = «nakdimon» then .grain else .condiments, ?_,rfl⟩
    intro g
    cases g <;> decide

theorem storehouses (wheat wood total : Nat) (h : total = wheat + wood) :
    60*wheat ≤ wood ↔ 61*wheat ≤ total := by
  omega

end Talmud.ThreeDonors
