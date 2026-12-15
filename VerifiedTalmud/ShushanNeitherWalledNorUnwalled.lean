import VerifiedTalmud.Catalog
/-! 2b:16–17. He does not accept the verbal analogy of “unwalled” and “unwalled”, which the mishna’s tanna relies on; the flags mark accepting the analogy and being Rabbi Yehoshua ben Korḥa. Shushan keeps Purim on the fifteenth although it was not walled since Joshua, so it follows neither the unwalled towns, which read on the fourteenth, nor the walled cities by the mishna’s criterion. -/
namespace Talmud.ShushanNeitherWalledNorUnwalled
open Catalog

def paragraph16 : List String := ["בשלמא", "רבי", "יהושע", "בן", "קרחה", "לא", "אמר", "כתנא", "דידן", "דלית", "ליה", "פרזי", "פרזי", "אלא", "תנא", "דידן", "מ\"ט", "לא", "אמר", "כר'", "יהושע", "בן", "קרחה"]
def paragraph17 : List String := ["מ\"ט", "דהא", "אית", "ליה", "פרזי", "פרזי", "הכי", "קאמר", "אלא", "שושן", "דעבד'", "כמאן", "לא", "כפרזים", "ולא", "כמוקפין"]

def words : List String := paragraph16 ++ paragraph17
abbrev explainsLikeMishna (holdsPeraziAnalogy isYehoshuaBenKorha : Bool) : Bool := holdsPeraziAnalogy && !isYehoshuaBenKorha
abbrev shushanDay : Nat := 15
abbrev unwalledDay : Nat := 14

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehoshua-b-korha» then decide ((words.drop 1).take 4 = ["רבי", "יהושע", "בן", "קרחה"]) else
  false

theorem textualCase (h : Bool) :
    (inPassage «rabbi-yehoshua-b-korha» = true ∧
     (words.drop 9).take 4 = ["דלית", "ליה", "פרזי", "פרזי"]) ∧
    (explainsLikeMishna true false = true ∧ explainsLikeMishna h true = false) := by
  refine ⟨by decide, ?_⟩
  cases h <;> decide

theorem consequence  :
    (inPassage «rabbi-yehoshua-b-korha» = true ∧
     (words.drop 31).take 8 = ["אלא", "שושן", "דעבד'", "כמאן", "לא", "כפרזים", "ולא", "כמוקפין"]) ∧
    (shushanDay = 15 ∧ shushanDay ≠ unwalledDay) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ShushanNeitherWalledNorUnwalled
