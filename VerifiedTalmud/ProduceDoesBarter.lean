import VerifiedTalmud.Catalog
/-! 46b:1–3. Barter. Barter too. -/
namespace Talmud.ProduceDoesBarter
open Catalog

def paragraph1 : List String := ["כל", "הנישום", "דמים", "באחר", "כיון", "שזכה", "זה", "נתחייב", "זה", "בחליפין"]
def paragraph2 : List String := ["ה\"נ", "מסתברא", "מדקתני", "סיפא", "כיצד", "החליף", "שור", "בפרה", "או", "חמור", "בשור", "שמע", "מינה"]
def paragraph3 : List String := ["ולמאי", "דסליק", "אדעתיה", "מעיקרא", "מטבע", "מאי", "כיצד", "הכי", "קאמר", "ופירי", "נמי", "עבדי", "חליפין", "כיצד", "החליף", "שור", "בפרה", "או", "חמור", "בשור"]

def words : List String := paragraph1 ++ paragraph2 ++ paragraph3
abbrev barter5307 : Bool := true

theorem textualCase  :
    ((words.drop 4).take 6 = ["כיון", "שזכה", "זה", "נתחייב", "זה", "בחליפין"]) ∧
    (barter5307 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 32).take 4 = ["ופירי", "נמי", "עבדי", "חליפין"]) ∧
    (barter5307 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ProduceDoesBarter
