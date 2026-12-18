import VerifiedTalmud.Catalog
/-! 61b:14. Seven. Saliva, bean water, urine. -/
namespace Talmud.SevenSubstancesOnTheStain
open Catalog

def words : List String := ["מתני׳", "שבעה", "סמנין", "מעבירין", "על", "הכתם", "רוק", "תפל", "ומי", "גריסין", "ומי", "רגלים", "ונתר", "ובורית"]

abbrev substances2766 : List String := ["saliva","bean water","urine","natron","borit","Cimolian earth","potash"]

theorem textualCase  :
    ((words.drop 1).take 5 = ["שבעה", "סמנין", "מעבירין", "על", "הכתם"]) ∧
    (substances2766.length = 7) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 6).take 8 = ["רוק", "תפל", "ומי", "גריסין", "ומי", "רגלים", "ונתר", "ובורית"]) ∧
    (substances2766.take 3 = ["saliva","bean water","urine"]) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.SevenSubstancesOnTheStain
