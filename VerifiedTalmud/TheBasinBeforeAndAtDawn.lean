import VerifiedTalmud.Catalog
/-! 21b:1. In the aligned explanation Rabbi Ḥiyya bar Yosef disqualifies after any raising during the night, while Rabbi Yoḥanan tests dawn for actual disqualification. Staying submerged all night through dawn satisfies the latter validity test. The converse fails because the earlier period is also governed by a preventive decree. -/
namespace Talmud.TheBasinBeforeAndAtDawn
open Catalog

def words : List String := ["איכא", "בינייהו", "גזירת", "שיקוע"]

abbrev strict347 (early dawn : Bool) := !early && !dawn
abbrev valid347 (dawn : Bool) := !dawn

theorem textualCase (e d : Bool) :
    ((words.drop 0).take 4 = ["איכא", "בינייהו", "גזירת", "שיקוע"]) ∧
    (strict347 e d ≠ valid347 d ↔ e = true ∧ d = false) := by
  refine ⟨by decide, ?_⟩
  cases e <;> cases d <;> decide

theorem consequence (e d : Bool) :
    ((words.drop 2).take 2 = ["גזירת", "שיקוע"]) ∧
    ((strict347 e d = true → valid347 d = true) ∧ (valid347 false = true ∧ strict347 true false = false)) := by
  refine ⟨by decide, ?_⟩
  cases e <;> cases d <;> decide

end Talmud.TheBasinBeforeAndAtDawn
