import VerifiedTalmud.Catalog
/-! 63b:7. The flags mark giving a bill of divorce and marrying her. If they wish, one divorces and the other marries: exactly one does each. The first flag marks that another man is with him, the second that he is lying. A liar with another present is afraid, so he will not lie there. -/
namespace Talmud.AnotherBesideHimMakesHimTremble
open Catalog

def words : List String := ["תנן", "רצו", "אחד", "נותן", "גט", "ואחד", "כונס", "תיובתא", "דרב", "אמר", "לך", "רב", "שאני", "התם", "דכיון", "דאיכא", "אחר", "בהדיה", "אירתותי", "מירתת"]

abbrev oneEach (divorce marry : Bool) : Bool := divorce != marry
abbrev fears (anotherPresent liar : Bool) : Bool := anotherPresent && liar

def inPassage (p : Person) : Bool :=
  if p = «rav» then decide ((words.drop 8).take 1 = ["דרב"]) else
  false

theorem textualCase (d m : Bool) :
    (inPassage «rav» = true ∧
     (words.drop 1).take 6 = ["רצו", "אחד", "נותן", "גט", "ואחד", "כונס"]) ∧
    (oneEach d m = true ↔ d ≠ m) := by
  refine ⟨by decide, ?_⟩
  cases d <;> cases m <;> decide

theorem consequence (a l : Bool) :
    (inPassage «rav» = true ∧
     (words.drop 14).take 6 = ["דכיון", "דאיכא", "אחר", "בהדיה", "אירתותי", "מירתת"]) ∧
    (fears a l = true ↔ a = true ∧ l = true) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases l <;> decide

end Talmud.AnotherBesideHimMakesHimTremble
