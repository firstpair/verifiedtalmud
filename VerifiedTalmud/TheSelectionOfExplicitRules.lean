import VerifiedTalmud.Catalog
/-! The answer begins at Bava Metzia 95a:25. Restrict the list to applicable cases with explicit textual support. For a derived case both possible answers give the same omission. This is a test of the proposed selection rule. The competing outcomes for an inferred exemption are observationally indistinguishable in the list. -/
namespace Talmud.TheSelectionOfExplicitRules
open Catalog

def earlier : List String := ["אלא", "תנא", "מילתא"]
def later : List String := ["דכתיבא", "בהדיא", "קתני", "דאתיא", "מדרשא", "לא", "קתני"]

abbrev taught1900 (explicitText applicable : Bool) := explicitText && applicable

theorem textualCase (a : Bool) :
    (earlier ++ later.take 3 = ["אלא","תנא","מילתא","דכתיבא","בהדיא","קתני"]) ∧
    (taught1900 false a = taught1900 false (!a) ∧ taught1900 false a = false) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

theorem consequence (e : Bool) :
    (earlier.drop 1 = ["תנא","מילתא"] ∧ later.drop 3 = ["דאתיא","מדרשא","לא","קתני"]) ∧
    (taught1900 e true ≠ taught1900 e false ↔ e = true) := by
  refine ⟨by decide, ?_⟩
  cases e <;> decide

end Talmud.TheSelectionOfExplicitRules
