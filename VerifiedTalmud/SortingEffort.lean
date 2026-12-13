import VerifiedTalmud.Catalog
/-! Beitzah 14b:4–8. SOURCE: the Gemara reinterprets greater
as requiring more labor even when smaller in quantity. MODEL:
strict comparisons only, no ruling on ties. Stratification describes
the two reported cases, not a physical theory of all mixtures. -/
namespace Talmud.SortingEffort
open Catalog

def exceptionCase (teacher : Person) (food waste takeFood takeWaste : Nat) :=
  teacher=«rabban-gamliel» ∧ waste<food ∧ takeFood<takeWaste

theorem amountAlone (f w : Nat) :
    (∃ x y, exceptionCase «rabban-gamliel» f w x y) ↔ w<f := by
  constructor
  · rintro ⟨x,y,h⟩
    exact h.2.1
  · intro h
    exact ⟨1,2,rfl,h,by decide⟩

theorem counterexamples (w f n : Nat) (h : w<f) :
    exceptionCase «rabban-gamliel» f w n (n+1) ∧ ¬ exceptionCase «rabban-gamliel» f w (n+1) n := by
  simp [exceptionCase,h]

theorem combine (a b c d e f g h : Nat)
    (x : exceptionCase «rabban-gamliel» a b c d) (y : exceptionCase «rabban-gamliel» e f g h) :
    exceptionCase «rabban-gamliel» (a+e) (b+f) (c+g) (d+h) := by
  simp [exceptionCase] at *
  omega

theorem pooling (n : Nat) :
    ¬ exceptionCase «rabban-gamliel» (n+2) n (n+1) n ∧
    ¬ exceptionCase «rabban-gamliel» n (n+1) n (n+2) ∧
    exceptionCase «rabban-gamliel» (n+2+n) (n+(n+1)) (n+1+n) (n+(n+2)) := by
  simp [exceptionCase]
  omega

def foodAbove (house : Person) (earth : Bool) :=
  house=«rabban-gamliel» ∧ earth=true

theorem reversal (e e' : Bool) :
    (¬ (foodAbove «rabban-gamliel» e ↔ foodAbove «rabban-gamliel» e')) ↔ e≠e' := by
  cases e <;> cases e' <;> simp [foodAbove]

theorem noFixedLayer :
    ¬ ∃ layer : Bool, ∀ e, foodAbove «rabban-gamliel» e ↔ layer=true := by
  rintro ⟨l,h⟩
  exact (reversal true false).mpr (by decide) ((h true).trans (h false).symm)

end Talmud.SortingEffort
