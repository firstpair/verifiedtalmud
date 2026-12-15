import VerifiedTalmud.Catalog
/-! 3a:3–4. Benefit is forbidden by rabbinic law, and there is no Torah misuse. The flags mark the rabbinic level and a gentile’s consecration. Misuse is linked to teruma by “sin”, and teruma is written of “the children of Israel”, not gentiles. The first flag marks an Israelite owner, the second use of the item. -/
namespace Talmud.GentileConsecrationsBenefitAndMisuse
open Catalog

def paragraph3 : List String := ["אמר", "מר", "מוקדשי", "עובדי", "כוכבים", "לא", "נהנין", "ולא", "מועלין", "לא", "נהנין", "מדרבנן", "ולא", "מועלין", "מדאורייתא"]
def paragraph4 : List String := ["מ\"ט", "דכתיב", "(ויקרא", "ה,", "טו)", "נפש", "כי", "תמעול", "מעל", "וחטאה", "בשגגה", "וילפינן", "חטא", "חטא", "מתרומה", "ובתרומה", "כתיב", "(במדבר", "יח,", "כג)", "בני", "ישראל", "ולא", "עובדי", "כוכבים"]

def words : List String := paragraph3 ++ paragraph4
abbrev benefitForbidden (rabbinicLevel gentile : Bool) : Bool := !gentile || rabbinicLevel
abbrev liableMisuse (israeliteOwner used : Bool) : Bool := israeliteOwner && used

theorem textualCase  :
    ((words.drop 9).take 6 = ["לא", "נהנין", "מדרבנן", "ולא", "מועלין", "מדאורייתא"]) ∧
    (benefitForbidden true true = true ∧ benefitForbidden false true = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (u : Bool) :
    ((words.drop 35).take 5 = ["בני", "ישראל", "ולא", "עובדי", "כוכבים"]) ∧
    (liableMisuse false u = false) := by
  refine ⟨by decide, ?_⟩
  cases u <;> decide

end Talmud.GentileConsecrationsBenefitAndMisuse
