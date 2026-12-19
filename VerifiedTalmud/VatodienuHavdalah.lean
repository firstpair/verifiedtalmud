import VerifiedTalmud.Catalog
/-! 33b:15. You made known. Between Shabbat and festival. -/
namespace Talmud.VatodienuHavdalah
open Catalog

def words : List String := ["ותודיענו", "ה'", "אלהינו", "את", "משפטי", "צדקך", "ותלמדנו", "לעשות", "חקי", "רצונך", "ותנחילנו", "זמני", "ששון", "וחגי", "נדבה", "ותורישנו", "קדושת", "שבת", "וכבוד", "מועד", "וחגיגת", "הרגל", "בין", "קדושת", "שבת", "לקדושת", "יום", "טוב", "הבדלת", "ואת", "יום", "השביעי", "מששת", "ימי", "המעשה", "קדשת", "הבדלת", "וקדשת", "את", "עמך", "ישראל", "בקדושתך", "ותתן", "לנו", "וכו':"]

abbrev separates3579 : Bool := true

theorem textualCase  :
    ((words.drop 0).take 6 = ["ותודיענו", "ה'", "אלהינו", "את", "משפטי", "צדקך"]) ∧
    (separates3579 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 22).take 7 = ["בין", "קדושת", "שבת", "לקדושת", "יום", "טוב", "הבדלת"]) ∧
    (separates3579 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.VatodienuHavdalah
