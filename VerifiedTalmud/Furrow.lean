import VerifiedTalmud.Catalog

namespace Talmud.Furrow
open Catalog

/- SOURCE: Jerusalem Makkot 3:8:1. Eight prohibitions are
listed for one furrow. Onias ben Hakhinai proposes adding
wearing mixed fibers. His interlocutors object אינו השם and
he replies that the nazir is likewise outside the category.

MODELING: hold the seven entries apart from the nazir fixed.
We need no decomposition of these seven. Test a filter that
admits every proposed item in the category and excludes every
item outside it. This is a conditional reading of the argument,
not a ruling on liability or an identification with a Bavli name. -/
inductive Item where | nazir | garment
  deriving DecidableEq
open Item

abbrev Selection := Item → Bool

def tally (rest : Nat) (f : Selection) :=
  rest + (if f nazir then 1 else 0) + (if f garment then 1 else 0)

def original : Selection
  | nazir => true
  | garment => false

def reply (p : Person) (inside : Selection) :=
  p = «onias-b-hakhinai» ∧ (inside garment = false → inside nazir = false)

def uniform (inside f : Selection) := ∀ x, f x = inside x

theorem retain_forces_addition (inside f : Selection)
    (h : reply «onias-b-hakhinai» inside) (u : uniform inside f) :
    f nazir = true → f garment = true := by
  rw [u nazir, u garment]
  have := h.2
  grind

theorem no_filter_for_list :
    ¬ ∃ inside, reply «onias-b-hakhinai» inside ∧ uniform inside original := by
  rintro ⟨inside,h,u⟩
  have bad : false = true := retain_forces_addition _ _ h u rfl
  contradiction

theorem outcomes (inside f : Selection) (base : Nat)
    (h : reply «onias-b-hakhinai» inside) (u : uniform inside f) :
    (tally base f = base ∧ f garment = false) ∨
    (tally base f = base + 1 ∧ f nazir = false ∧ f garment = true) ∨
    (tally base f = base + 2 ∧ f nazir = true) := by
  have := retain_forces_addition _ _ h u
  cases a : f nazir <;> cases b : f garment <;> simp [tally,a,b] <;> grind

theorem same_total_other_list (inside f : Selection)
    (h : reply «onias-b-hakhinai» inside) (u : uniform inside f) :
    tally 7 f = tally 7 original ↔ f nazir = false ∧ f garment = true := by
  have := retain_forces_addition _ _ h u
  cases a : f nazir <;> cases b : f garment <;> simp [tally,a,b,original] <;> grind

theorem objection_or_extension (inside f : Selection)
    (h : reply «onias-b-hakhinai» inside) (u : uniform inside f) :
    (inside garment = false → tally 7 f = 7) ∧
    (f nazir = true → tally 7 f = 9) := by
  have := retain_forces_addition _ _ h u
  have := u garment
  unfold tally
  grind

end Talmud.Furrow
