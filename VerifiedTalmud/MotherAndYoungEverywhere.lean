import VerifiedTalmud.Catalog
/-! 78a:5. The flag says whether in the Land. Both. -/
namespace Talmud.MotherAndYoungEverywhere
open Catalog

def words : List String := ["מתני׳", "אותו", "ואת", "בנו", "נוהג", "בין", "בארץ", "בין", "בח\"ל", "בפני", "הבית", "ושלא", "בפני", "הבית", "בחולין", "ובמוקדשין"]

abbrev applies3555 (inLand : Bool) : Bool := true

theorem textualCase  :
    ((words.drop 1).take 8 = ["אותו", "ואת", "בנו", "נוהג", "בין", "בארץ", "בין", "בח\"ל"]) ∧
    (applies3555 false = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 14).take 2 = ["בחולין", "ובמוקדשין"]) ∧
    (applies3555 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.MotherAndYoungEverywhere
