import VerifiedTalmud.Catalog
/-! 26a:15. Asked. Two exclusions. -/
namespace Talmud.TwoExclusionsWritten
open Catalog

def words : List String := ["הניחא", "למ\"ד", "אין", "מלמדין", "אלא", "למאן", "דאמר", "מלמדין", "מאי", "איכא", "למימר", "תרי", "מיעוטי", "כתיבי", "כתיב", "ושמו", "וכתיב", "(דברים", "כא,", "ו)", "הערופה"]

abbrev exclusions3790 : Nat := 2

theorem textualCase  :
    ((words.drop 4).take 7 = ["אלא", "למאן", "דאמר", "מלמדין", "מאי", "איכא", "למימר"]) ∧
    (exclusions3790 = 2) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 11).take 3 = ["תרי", "מיעוטי", "כתיבי"]) ∧
    (exclusions3790 = 2) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TwoExclusionsWritten
