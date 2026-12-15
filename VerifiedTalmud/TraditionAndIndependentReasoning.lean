import VerifiedTalmud.Catalog
/-! 6b:10. In the simplified contrast, a reasoned result depends on ability to infer and a transmitted result depends on hearing. Compare the two with ability fixed. Use the unreceived tradition in the reply as a counterexample to a general inference about reasoning ability. -/
namespace Talmud.TraditionAndIndependentReasoning
open Catalog

def words : List String := ["א\"ל", "אביי", "אטו", "כל", "דלא", "ידע", "הא", "דר'", "יצחק", "לאו", "גברא", "רבה", "הוא", "בשלמא", "מילתא", "דתליא", "בסברא", "לחיי", "הא", "גמרא", "היא", "וגמרא", "לא", "שמיע", "ליה"]

abbrev ignorancePossible (tradition heard reasons : Bool) := if tradition then !heard else !reasons

def inPassage (p : Person) : Bool :=
  if p = «abaye» then decide ((words.drop 1).take 1 = ["אביי"]) else
  if p = «rabbi-yitzhak» then decide ((words.drop 7).take 2 = ["דר'", "יצחק"]) else
  false

theorem textualCase (h : Bool) :
    (inPassage «abaye» = true ∧
     inPassage «rabbi-yitzhak» = true ∧
     (words.drop 0).take 13 = ["א\"ל", "אביי", "אטו", "כל", "דלא", "ידע", "הא", "דר'", "יצחק", "לאו", "גברא", "רבה", "הוא"] ∧
     (words.drop 13).take 5 = ["בשלמא", "מילתא", "דתליא", "בסברא", "לחיי"]) ∧
    (ignorancePossible false h true = false) := by
  refine ⟨by decide, ?_⟩
  cases h <;> decide

theorem consequence  :
    (inPassage «abaye» = true ∧
     inPassage «rabbi-yitzhak» = true ∧
     (words.drop 18).take 7 = ["הא", "גמרא", "היא", "וגמרא", "לא", "שמיע", "ליה"]) ∧
    (ignorancePossible true false true = true ∧ ignorancePossible false false true = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TraditionAndIndependentReasoning
