import VerifiedTalmud.Catalog
/-! 33b:13. The first flag marks an acquittal given in error, the second an error about a law stated explicitly in a verse. The error about atypical intercourse concerns a law not explicit in a verse, so the acquittal stands. The flags are as before. The Gemara seeks an acquittal that is not reversed; only an error about an explicit law would reverse it. -/
namespace Talmud.AcquittalForAtypicalIntercourse
open Catalog

def words : List String := ["אלא", "היכי", "דמי", "אין", "חוזרין", "א\"ר", "אבהו", "אמר", "רבי", "יוחנן", "כגון", "שטעה", "שלא", "כדרכה:"]

abbrev revokes (acquitted explicitInVerse : Bool) : Bool := acquitted && explicitInVerse

def inPassage (p : Person) : Bool :=
  if p = «rabbi-abahu» then decide ((words.drop 6).take 2 = ["אבהו", "אמר"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 8).take 2 = ["רבי", "יוחנן"]) else
  false

theorem textualCase (a : Bool) :
    (inPassage «rabbi-abahu» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 10).take 3 = ["כגון", "שטעה", "שלא"]) ∧
    (revokes a false = false) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

theorem consequence (e : Bool) :
    (inPassage «rabbi-abahu» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 0).take 5 = ["אלא", "היכי", "דמי", "אין", "חוזרין"]) ∧
    (revokes true e = e) := by
  refine ⟨by decide, ?_⟩
  cases e <;> decide

end Talmud.AcquittalForAtypicalIntercourse
