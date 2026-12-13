import VerifiedTalmud.Catalog

namespace Talmud.SpeakerOrder
open Catalog

/- SOURCE: Jerusalem Sanhedrin 4:7:1,4.
MODELING: Only who speaks first. Model the side and the greatest as possibly different seats in a ranked panel. No extension to the order of subsequent speakers. -/

inductive Topic where | money | purity | family
def first (side chief : Nat) : Topic → Nat
  | .money | .purity => chief
  | .family => side
def report (speaker source : Person) (side chief : Nat) (f : Topic → Nat) :=
  speaker = «rebbi-thema-b-pappaias» ∧ source = «rav-hoshaya» ∧
  f .money = chief ∧ f .purity = chief ∧ f .family = side

theorem reconstruct {s c : Nat} {f : Topic → Nat}
    (h : report «rebbi-thema-b-pappaias» «rav-hoshaya» s c f) :
    f = first s c := by
  rcases h with ⟨_,_,a,b,d⟩
  funext x
  cases x <;> simp [first,a,b,d]

theorem separates {s c : Nat} {f : Topic → Nat}
    (h : report «rebbi-thema-b-pappaias» «rav-hoshaya» s c f) (ne : s ≠ c) (x : Topic) :
    f x ≠ f .money ↔ x = .family := by
  rw [reconstruct h]
  cases x <;> simp [first,ne]

theorem collapsed {s c : Nat} {f : Topic → Nat}
    (h : report «rebbi-thema-b-pappaias» «rav-hoshaya» s c f) :
    (∀ x y, f x = f y) ↔ s = c := by
  rw [reconstruct h]
  constructor
  · exact fun e => e .family .money
  · rintro rfl x y
    cases x <;> cases y <;> rfl

end Talmud.SpeakerOrder
