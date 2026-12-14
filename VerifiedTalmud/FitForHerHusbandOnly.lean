import VerifiedTalmud.Catalog
/-! 35a:9–10. A true flag means she was violated. She stays permitted to her husband either way. A true flag means she was violated in the exchange of wives. -/
namespace Talmud.FitForHerHusbandOnly
open Catalog

def paragraph9 : List String := ["והאמר", "רב", "עמרם", "הא", "מילתא", "אמר", "לן", "רב", "ששת", "ואנהרינהו", "לעיינין", "ממתניתין", "אשת", "ישראל", "שנאנסה", "אף", "על", "פי", "שמותרת", "לבעלה", "פסולה", "לכהונה"]
def paragraph10 : List String := ["אמר", "רבא", "הכי", "קאמר", "אם", "היו", "כהנות", "נשואות", "לישראל", "נפסלו", "מן", "התרומה", "דבי", "נשייהו:"]

def words : List String := paragraph9 ++ paragraph10
abbrev fitForPriest (violated : Bool) := !violated
abbrev eatsFatherTeruma (violated : Bool) := !violated

def inPassage (p : Person) : Bool :=
  if p = «rav-amram» then decide ((words.drop 2).take 1 = ["עמרם"]) else
  if p = «rav-sheshet» then decide ((words.drop 8).take 1 = ["ששת"]) else
  if p = «rava» then decide ((words.drop 23).take 1 = ["רבא"]) else
  false

theorem textualCase (v : Bool) :
    (inPassage «rav-amram» = true ∧
     inPassage «rav-sheshet» = true ∧
     inPassage «rava» = true ∧
     (words.drop 15).take 7 = ["אף", "על", "פי", "שמותרת", "לבעלה", "פסולה", "לכהונה"]) ∧
    (fitForPriest v = true ↔ v = false) := by
  refine ⟨by decide, ?_⟩
  cases v <;> decide

theorem consequence (v : Bool) :
    (inPassage «rav-amram» = true ∧
     inPassage «rav-sheshet» = true ∧
     inPassage «rava» = true ∧
     (words.drop 26).take 8 = ["אם", "היו", "כהנות", "נשואות", "לישראל", "נפסלו", "מן", "התרומה"]) ∧
    (eatsFatherTeruma v = false ↔ v = true) := by
  refine ⟨by decide, ?_⟩
  cases v <;> decide

end Talmud.FitForHerHusbandOnly
