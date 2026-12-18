import VerifiedTalmud.Catalog
/-! 3a:7. Rav Ashi’s argument continues from 3a:6. Hold the prior learning test fixed and compare it with repeating that same condition. Read the unpointed verb as teaching. In the discussion’s model a person can learn yet lack the ability to teach orally. The conditions concern this particular argument. -/
namespace Talmud.TeachingAsAnIndependentCondition
open Catalog

def words : List String := ["האי", "מלמען", "ישמעו", "נפקא", "אלא", "ודאי", "למען", "ילמדו", "הוא"]

abbrev adds1625 (learn teach : Bool) := learn && !teach
def inPassage (p : Person) : Bool := [«rav-ashi»].contains p

theorem textualCase (l : Bool) :
    (inPassage «rav-ashi» = true ∧
     (words.drop 0).take 4 = ["האי", "מלמען", "ישמעו", "נפקא"]) ∧
    ((l && l) = l ∧ adds1625 l l = false) := by
  refine ⟨by decide, ?_⟩
  cases l <;> decide

theorem consequence (l t : Bool) :
    (inPassage «rav-ashi» = true ∧
     (words.drop 4).take 5 = ["אלא", "ודאי", "למען", "ילמדו", "הוא"]) ∧
    (l ≠ (l && t) ↔ adds1625 l t = true) := by
  refine ⟨by decide, ?_⟩
  cases l <;> cases t <;> decide

end Talmud.TeachingAsAnIndependentCondition
