import VerifiedTalmud.Catalog
/-! 23a:9–10. The first flag marks one who knew only the mishna, the second one who knew the baraita about lashes. Rav calls it a madra, and Rav Pappa explains this as an Arab whip. The flags are as before. Abaye first thought the pakia meant wicks; after hearing the baraita about lashes he understood a strap. -/
namespace Talmud.WhatIsThePakia
open Catalog

def paragraph9 : List String := ["מאי", "פקיע", "אמר", "רב", "מדרא", "מאי", "מדרא", "אמר", "רב", "פפא", "מטרקא", "דטייעי", "דפסיק", "רישיה"]
def paragraph10 : List String := ["אמר", "אביי", "מריש", "הוה", "אמינא", "הא", "דתנן", "בן", "ביבאי", "ממונה", "על", "הפקיע", "אמינא", "פתילתא", "כדתנן", "מבלאי", "מכנסי", "הכהנים", "ומהמייניהן", "מהן", "היו", "מפקיעין", "ובהן", "היו", "מדליקין", "כיון", "דשמענא", "להא", "דתניא", "ולא", "עוד", "אלא", "שלוקה", "מן", "הממונה", "בפקיע", "אמינא", "מאי", "פקיע", "נגדא"]

def words : List String := paragraph9 ++ paragraph10
abbrev pakiaIsStrap (mishnaOnly heardBaraita : Bool) : Bool := heardBaraita || !mishnaOnly

def inPassage (p : Person) : Bool :=
  if p = «rav» then decide ((words.drop 2).take 3 = ["אמר", "רב", "מדרא"]) else
  if p = «rav-pappa» then decide ((words.drop 7).take 3 = ["אמר", "רב", "פפא"]) else
  if p = «abaye» then decide ((words.drop 14).take 3 = ["אמר", "אביי", "מריש"]) else
  false

theorem textualCase (h : Bool) :
    (inPassage «rav» = true ∧
     inPassage «rav-pappa» = true ∧
     inPassage «abaye» = true ∧
     (words.drop 10).take 4 = ["מטרקא", "דטייעי", "דפסיק", "רישיה"]) ∧
    (pakiaIsStrap false h = true) := by
  refine ⟨by decide, ?_⟩
  cases h <;> decide

theorem consequence (h : Bool) :
    (inPassage «rav» = true ∧
     inPassage «rav-pappa» = true ∧
     inPassage «abaye» = true ∧
     (words.drop 50).take 4 = ["אמינא", "מאי", "פקיע", "נגדא"]) ∧
    (pakiaIsStrap true h = h) := by
  refine ⟨by decide, ?_⟩
  cases h <;> decide

end Talmud.WhatIsThePakia
