import VerifiedTalmud.Catalog
/-! 90b:9. The first flag marks the wife of a priest, the second that she was raped. Rape forbids her to a priest as willing adultery forbids a wife to an Israelite. Rav Pappa reports that Rava tested his students with this. The flags are as before. She may say she remains fit and the misfortune is his; the model records only that an Israelite’s wife is not forbidden by rape. -/
namespace Talmud.PriestsWifeWhoWasRaped
open Catalog

def words : List String := ["אמר", "רב", "פפא", "בדיק", "לן", "רבא", "אשת", "כהן", "שנאנסה", "יש", "לה", "כתובה", "או", "אין", "לה", "כתובה", "כיון", "דאונס", "לגבי", "כהן", "כרצון", "לגבי", "ישראל", "דמי", "אין", "לה", "כתובה", "או", "דילמא", "מצי", "אמרה", "ליה", "אנא", "הא", "חזינא"]

abbrev forbiddenToHusband (priestsWife raped : Bool) : Bool := priestsWife && raped

def inPassage (p : Person) : Bool :=
  if p = «rav-pappa» then decide ((words.drop 0).take 3 = ["אמר", "רב", "פפא"]) else
  if p = «rava» then decide ((words.drop 3).take 3 = ["בדיק", "לן", "רבא"]) else
  false

theorem textualCase (r : Bool) :
    (inPassage «rav-pappa» = true ∧
     inPassage «rava» = true ∧
     (words.drop 16).take 8 = ["כיון", "דאונס", "לגבי", "כהן", "כרצון", "לגבי", "ישראל", "דמי"]) ∧
    (forbiddenToHusband true r = r) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

theorem consequence (r : Bool) :
    (inPassage «rav-pappa» = true ∧
     inPassage «rava» = true ∧
     (words.drop 27).take 8 = ["או", "דילמא", "מצי", "אמרה", "ליה", "אנא", "הא", "חזינא"]) ∧
    (forbiddenToHusband false r = false) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

end Talmud.PriestsWifeWhoWasRaped
