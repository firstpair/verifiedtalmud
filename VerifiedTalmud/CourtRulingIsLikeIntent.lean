import VerifiedTalmud.Catalog
/-! 91b:1–2. It concerns an offering: remarriage on the court’s ruling is like intent and brings none, on witnesses it is unwitting and brings one. Plain Ravina is taken as Ravina I. The first baraita is the Rabbis’: forbidden women need no bill of divorce, except a married woman who remarried on the court’s ruling. -/
namespace Talmud.CourtRulingIsLikeIntent
open Catalog

def paragraph1 : List String := ["רבינא", "אמר", "לענין", "קרבן", "קתני", "עשו", "בית", "דין", "בהוראתן", "כזדון", "איש", "באשה", "ולא", "מתיא", "קרבן", "על", "פי", "עדים", "כשגגת", "איש", "באשה", "ומתיא", "קרבן"]
def paragraph2 : List String := ["ואיבעית", "אימא", "הא", "קמייתא", "רבנן", "היא", "ותריץ", "הכי", "חוץ", "מאשת", "איש", "ושניסת", "ע\"פ", "ב\"ד"]

def words : List String := paragraph1 ++ paragraph2
abbrev bringsOffering (byCourt byWitnesses : Bool) : Bool := byWitnesses && !byCourt
abbrev needsGet (forbidden courtRuled : Bool) : Bool := !forbidden || courtRuled

def inPassage (p : Person) : Bool :=
  if p = «ravina-(i)» then decide ((words.drop 0).take 2 = ["רבינא", "אמר"]) else
  false

theorem textualCase (w : Bool) :
    (inPassage «ravina-(i)» = true ∧
     (words.drop 5).take 5 = ["עשו", "בית", "דין", "בהוראתן", "כזדון"]) ∧
    (bringsOffering true w = false ∧ bringsOffering false true = true) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

theorem consequence (c : Bool) :
    (inPassage «ravina-(i)» = true ∧
     (words.drop 25).take 4 = ["הא", "קמייתא", "רבנן", "היא"]) ∧
    (needsGet true true = true ∧ needsGet true false = false ∧ needsGet false c = true) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

end Talmud.CourtRulingIsLikeIntent
