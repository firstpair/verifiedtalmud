import VerifiedTalmud.Catalog
/-! 21a:6. Not lit. His father’s house lit it. -/
namespace Talmud.WickOnANut
open Catalog

def words : List String := ["איתיביה", "כרך", "דבר", "שמדליקין", "בו", "ע\"ג", "דבר", "שאין", "מדליקין", "בו", "אין", "מדליקין", "בו", "(אמר)", "רשב\"ג", "של", "בית", "אבא", "היו", "כורכין", "פתילה", "על", "גבי", "אגוז", "ומדליקין", "קתני", "מיהת", "מדליקין"]

abbrev lights3663 : Bool := true

def inPassage (p : Person) : Bool :=
  if p = «rabban-shimon-b-gamliel-(ii)» then decide ((words.drop 14).take 1 = ["רשב\"ג"]) else
  false

theorem textualCase  :
    (inPassage «rabban-shimon-b-gamliel-(ii)» = true ∧
     (words.drop 1).take 12 = ["כרך", "דבר", "שמדליקין", "בו", "ע\"ג", "דבר", "שאין", "מדליקין", "בו", "אין", "מדליקין", "בו"]) ∧
    (lights3663 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabban-shimon-b-gamliel-(ii)» = true ∧
     (words.drop 15).take 10 = ["של", "בית", "אבא", "היו", "כורכין", "פתילה", "על", "גבי", "אגוז", "ומדליקין"]) ∧
    (lights3663 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.WickOnANut
