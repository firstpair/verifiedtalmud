import VerifiedTalmud.Catalog
/-! 37a:2–4. If whatever imparts impurity negates the count, labor blood negates it; if only what causes ziva negates, it does not. Labor blood imparts impurity but does not cause ziva. An accidental emission of ziva does not cause ziva yet negates the count, so the criterion cannot be causation alone. -/
namespace Talmud.LaborBloodAndTheCleanDays
open Catalog

def paragraph2 : List String := ["בעי", "רבא", "קושי", "מהו", "שתסתור", "בזיבה"]
def paragraph3 : List String := ["דבר", "המטמא", "סותר", "והאי", "נמי", "מטמא", "כימי", "נדה", "הוא", "או", "דילמא", "דבר", "הגורם", "סותר", "והאי", "לאו", "גורם", "הוא"]
def paragraph4 : List String := ["א\"ל", "אביי", "אונס", "בזיבה", "יוכיח", "שאינו", "גורם", "וסותר"]

def words : List String := paragraph2 ++ paragraph3 ++ paragraph4
abbrev negatesCount (byImpurity causes imparts : Bool) : Bool := if byImpurity then imparts else causes

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 0).take 2 = ["בעי", "רבא"]) else
  if p = «abaye» then decide ((words.drop 24).take 2 = ["א\"ל", "אביי"]) else
  false

theorem textualCase  :
    (inPassage «rava» = true ∧
     inPassage «abaye» = true ∧
     (words.drop 6).take 3 = ["דבר", "המטמא", "סותר"]) ∧
    (negatesCount true false true = true ∧ negatesCount false false true = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rava» = true ∧
     inPassage «abaye» = true ∧
     (words.drop 26).take 6 = ["אונס", "בזיבה", "יוכיח", "שאינו", "גורם", "וסותר"]) ∧
    (negatesCount false false true = false ∧ negatesCount true false true = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.LaborBloodAndTheCleanDays
