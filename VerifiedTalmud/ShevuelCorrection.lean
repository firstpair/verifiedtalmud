import VerifiedTalmud.Catalog
/-! Nedarim 10b:10. The proposed substitutes are transcribed
in order. The Gemara objects that the first expression denotes Shevuel.
This is a textual comparison, not a rule for interpreting arbitrary vows. -/
namespace Talmud.ShevuelCorrection
open Catalog

def initial : List String := ["שבואל", "שבותיאל", "שקוקאל"]
def corrected : List String := ["שבובאל", "שבותיאל", "שקוקאל"]
def patronymic : List String := ["שבואל", "בן", "גרשום"]

def label (p : Person) (w : String) := p = «shevuel» ∧ w = "שבואל"
theorem minimal : initial.tail = corrected.tail ∧ initial.head? ≠ corrected.head? := by decide
theorem removed (w : String) : w ∈ initial ∧ w ∉ corrected ↔ label «shevuel» w := by
  simp [initial,corrected,label]
  grind
theorem absent (w : String) (h : label «shevuel» w) : w ∉ corrected := ((removed w).mpr h).2
theorem replacement (w : String) : w ∈ corrected ∧ w ∉ initial ↔ w = "שבובאל" := by
  simp [initial,corrected]
  grind
theorem objection : ∃ w, label «shevuel» w ∧ initial.head? = some w ∧ patronymic.head? = some w :=
  ⟨"שבואל",⟨rfl,rfl⟩,rfl,rfl⟩

end Talmud.ShevuelCorrection
