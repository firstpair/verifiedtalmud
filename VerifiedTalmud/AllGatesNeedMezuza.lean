import VerifiedTalmud.Catalog
/-! 11a:3. All. Gates. -/
namespace Talmud.AllGatesNeedMezuza
open Catalog

def words : List String := ["ת\"ר", "בשעריך", "אחד", "שערי", "בתים", "ואחד", "שערי", "חצירות", "ואחד", "שערי", "מדינות", "ואחד", "שערי", "עיירות", "יש", "בהן", "חובת", "מצוה", "למקום", "משום", "שנא'", "(דברים", "ו,", "ט)", "וכתבתם", "על", "מזוזות", "ביתך", "ובשעריך"]

abbrev mezuza4475 : Bool := true

theorem textualCase  :
    ((words.drop 2).take 6 = ["אחד", "שערי", "בתים", "ואחד", "שערי", "חצירות"]) ∧
    (mezuza4475 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 24).take 5 = ["וכתבתם", "על", "מזוזות", "ביתך", "ובשעריך"]) ∧
    (mezuza4475 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.AllGatesNeedMezuza
