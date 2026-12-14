import VerifiedTalmud.Catalog
/-! 69b:16. The first flag marks knowing that God is truthful, the second that they did not see the attribute. Rabbi Elazar (ben Pedat) answers that both held. Since He is truthful, they would not say of Him what they did not see; without that reason the omission would not be justified. -/
namespace Talmud.ProphetsWhoWouldNotLie
open Catalog

def words : List String := ["ורבנן", "היכי", "עבדי", "הכי", "ועקרי", "תקנתא", "דתקין", "משה", "אמר", "רבי", "אלעזר", "מתוך", "שיודעין", "בהקב\"ה", "שאמתי", "הוא", "לפיכך", "לא", "כיזבו", "בו"]

abbrev mayOmitPraise (knowsHeIsTruthful praiseNotSeen : Bool) : Bool := knowsHeIsTruthful && praiseNotSeen

def inPassage (p : Person) : Bool :=
  if p = «rabbi-elazar-b-pedat» then decide ((words.drop 9).take 2 = ["רבי", "אלעזר"]) else
  if p = «moses» then decide ((words.drop 7).take 1 = ["משה"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-elazar-b-pedat» = true ∧
     inPassage «moses» = true ∧
     (words.drop 4).take 4 = ["ועקרי", "תקנתא", "דתקין", "משה"]) ∧
    (mayOmitPraise true true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (s : Bool) :
    (inPassage «rabbi-elazar-b-pedat» = true ∧
     inPassage «moses» = true ∧
     (words.drop 16).take 4 = ["לפיכך", "לא", "כיזבו", "בו"]) ∧
    (mayOmitPraise false s = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.ProphetsWhoWouldNotLie
