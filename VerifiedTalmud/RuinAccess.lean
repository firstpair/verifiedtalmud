import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Eruvin 8:3:4,6. Allocation for Sabbath use without a common eruv.
MODELING: only a single owner using the ruin through one of two access
routes. A separate test compares two readings of the rule about a rim and its gap. No change in title follows from an assignment of use.
-/

namespace Talmud.RuinAccess
open Catalog

inductive Route where | door | window
open Route

def supports (authority : Person) (r : Route) :=
  (authority = «rabbi-yochanan-b-napacha» ∧ r = door) ∨
  (authority = «rabbi-yonatan» ∧ r = window)

/-- Each statement constrains one route. Neither denies the other. -/
def conforms {α : Type} (authority : Person) (assignment : α → Route → α) :=
  ∀ owner r, supports authority r → assignment owner r = owner

theorem combinedCoverage {α : Type} (f : α → Route → α) :
    (conforms «rabbi-yochanan-b-napacha» f ∧ conforms «rabbi-yonatan» f) ↔
    ∀ owner r, f owner r = owner := by
  constructor
  · rintro ⟨h,y⟩ owner r
    cases r with
    | door => exact h owner door (Or.inl ⟨rfl,rfl⟩)
    | window => exact y owner window (Or.inr ⟨rfl,rfl⟩)
  · exact fun p => ⟨fun o r _ => p o r, fun o r _ => p o r⟩

theorem doorNotEnough {α : Type} (a b : α) (distinct : a ≠ b) :
    ∃ f : α → Route → α, conforms «rabbi-yochanan-b-napacha» f ∧
      ¬conforms «rabbi-yonatan» f ∧ f a window = b := by
  let f := fun o (r : Route) => match r with | door => o | window => b
  refine ⟨f, ?_, ?_, rfl⟩
  · intro o r hr
    simp [supports, «rabbi-yochanan-b-napacha», «rabbi-yonatan»] at hr
    rw [hr]
  · exact fun h => distinct (h a window (Or.inr ⟨rfl,rfl⟩)).symm

theorem geometryInsufficient {α : Type} (a b : α) (distinct : a ≠ b) :
    ¬∃ f : Route → α, conforms «rabbi-yochanan-b-napacha» (fun _ => f) ∧
      conforms «rabbi-yonatan» (fun _ => f) := by
  rintro ⟨f, h⟩
  have own := (combinedCoverage (fun _ => f)).mp h
  exact distinct ((own a window).symm.trans (own b window))

def total (teacher : Person) (left gap right : Nat) :=
  teacher = «rabbi-yochanan-b-napacha» ∧ 4 ≤ left + gap + right ∧ gap < left + right

def separate (questioner : Person) (left gap right : Nat) :=
  questioner = «rav-zera» ∧ 4 ≤ left + gap + right ∧ gap < left ∧ gap < right

theorem discrepancy (a g b : Nat) :
    (total «rabbi-yochanan-b-napacha» a g b ∧ ¬separate «rav-zera» a g b) ↔
    4 ≤ a + g + b ∧ min a b ≤ g ∧ g < a+b := by
  simp [total, separate]
  omega

theorem equalWidth (g : Nat) :
    (∃ a b, a + g + b = 4 ∧ total «rabbi-yochanan-b-napacha» a g b) ↔
      g ≤ 1 := by
  constructor
  · rintro ⟨a,b,eq,h⟩
    unfold total at h
    omega
  · intro h
    exact ⟨1,3-g,by omega,rfl,by omega,by omega⟩

theorem bothSides (g : Nat) :
    (∃ a b, a + g + b = 4 ∧ separate «rav-zera» a g b) ↔ g = 0 := by
  constructor
  · rintro ⟨a,b,eq,h⟩
    unfold separate at h
    omega
  · rintro rfl
    exact ⟨2,2,rfl,rfl,by decide,by decide,by decide⟩

theorem missingSecondSide :
    total «rabbi-yochanan-b-napacha» 2 1 1 ∧
    ¬separate «rav-zera» 2 1 1 := by
  rw [discrepancy]
  decide

end Talmud.RuinAccess
