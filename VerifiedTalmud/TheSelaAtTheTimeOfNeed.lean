import VerifiedTalmud.Catalog
/-! 63a:1. The closing list in 62b:19 names loving neighbors, drawing relatives near and marrying a niece. Hold these fixed and let the loan flag denote a sela lent to the poor person. Isaiah 58:9 supplies the promise. Test only membership in the described group, without asserting a converse about divine response. -/
namespace Talmud.TheSelaAtTheTimeOfNeed
open Catalog

def words : List String := ["והמלוה", "סלע", "לעני", "בשעת", "דחקו", "עליו", "הכתוב", "אומר", "(ישעיהו", "נח,", "ט)", "אז", "תקרא", "וה'", "יענה", "תשוע", "ויאמר", "הנני:"]

abbrev list1757 (neighbors relatives niece loan timely : Bool) := neighbors && relatives && niece && loan && timely

def inPassage (p : Person) : Bool :=
  if p = «isaiah» then decide ((words.drop 8).take 1 = ["(ישעיהו"]) else
  false

theorem textualCase (l t : Bool) :
    (inPassage «isaiah» = true ∧
     (words.drop 0).take 5 = ["והמלוה", "סלע", "לעני", "בשעת", "דחקו"] ∧
     (words.drop 5).take 3 = ["עליו", "הכתוב", "אומר"]) ∧
    (list1757 true true true l t = true ↔ l = true ∧ t = true) := by
  refine ⟨by decide, ?_⟩
  cases l <;> cases t <;> decide

theorem consequence (n r s l : Bool) :
    (inPassage «isaiah» = true ∧
     (words.drop 3).take 2 = ["בשעת", "דחקו"] ∧
     (words.drop 11).take 7 = ["אז", "תקרא", "וה'", "יענה", "תשוע", "ויאמר", "הנני:"]) ∧
    (list1757 n r s l true ≠ list1757 n r s l false ↔ n = true ∧ r = true ∧ s = true ∧ l = true) := by
  refine ⟨by decide, ?_⟩
  cases n <;> cases r <;> cases s <;> cases l <;> decide

end Talmud.TheSelaAtTheTimeOfNeed
