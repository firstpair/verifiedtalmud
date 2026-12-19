import VerifiedTalmud.Catalog
/-! 28b:5. Nullified. Do not covet. -/
namespace Talmud.DoNotCovetSilver
open Catalog

def words : List String := ["א\"כ", "ביטלת", "(דברים", "ז,", "כה)", "לא", "תחמוד", "כסף", "וזהב", "עליהם", "ולקחת", "לך"]

abbrev covet4592 : Bool := false

theorem textualCase  :
    ((words.drop 0).take 2 = ["א\"כ", "ביטלת"]) ∧
    (covet4592 = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 5).take 5 = ["לא", "תחמוד", "כסף", "וזהב", "עליהם"]) ∧
    (covet4592 = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.DoNotCovetSilver
