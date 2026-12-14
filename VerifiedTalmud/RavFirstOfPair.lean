import VerifiedTalmud.Catalog
/-! 24a:10–11. Number the two animals set aside. Rav’s stated preference is for the first. The model has only the two animals of one pair. -/
namespace Talmud.RavFirstOfPair
open Catalog

def paragraph10 : List String := ["אמר", "רב", "בעלי", "חיין", "אינן", "נידחין", "כשהוא", "מתכפר", "בשני", "שבזוג", "ראשון", "מתכפר", "ואידך", "הוה", "ליה", "אחריות", "וקתני", "דיחיד", "מתה"]
def paragraph11 : List String := ["רב", "לטעמיה", "דאמר", "מצוה", "בראשון"]

def words : List String := paragraph10 ++ paragraph11
abbrev atonesWith (firstAvailable : Bool) : Nat := if firstAvailable then 1 else 2

def inPassage (p : Person) : Bool :=
  if p = «rav» then decide ((words.drop 0).take 2 = ["אמר", "רב"]) else
  false

theorem textualCase (f : Bool) :
    (inPassage «rav» = true ∧
     (words.drop 19).take 5 = ["רב", "לטעמיה", "דאמר", "מצוה", "בראשון"]) ∧
    (atonesWith f = 1 ↔ f = true) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

theorem consequence (a b : Bool) :
    (inPassage «rav» = true ∧
     (words.drop 6).take 6 = ["כשהוא", "מתכפר", "בשני", "שבזוג", "ראשון", "מתכפר"]) ∧
    (atonesWith a = atonesWith b ↔ a = b) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

end Talmud.RavFirstOfPair
