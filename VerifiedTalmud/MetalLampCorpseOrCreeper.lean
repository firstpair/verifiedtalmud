import VerifiedTalmud.Catalog
/-! 14b:4–5. Degree 0 stands for a primary source of impurity and 1 for first-degree impurity. The first flag marks a metal lamp, the second contact with one made impure by a corpse; a creeping animal always leaves the lamp at first degree. Only metal touched by one impure from a corpse becomes a primary source, so the distinction the mishna draws picks out a metal lamp. -/
namespace Talmud.MetalLampCorpseOrCreeper
open Catalog

def paragraph4 : List String := ["אמר", "רבא", "מתניתין", "קשיתיה", "מאי", "איריא", "דתני", "נר", "שנטמא", "בטמא", "מת", "ניתני", "שנטמא", "בשרץ"]
def paragraph5 : List String := ["אלא", "איזהו", "דבר", "שחלוקה", "טומאתו", "בין", "טומאת", "מת", "לשרץ", "הוי", "אומר", "זה", "מתכת"]

def words : List String := paragraph4 ++ paragraph5
abbrev lampDegree (metal byCorpse : Bool) : Nat := if metal && byCorpse then 0 else 1

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 0).take 4 = ["אמר", "רבא", "מתניתין", "קשיתיה"]) else
  false

theorem textualCase (m : Bool) :
    (inPassage «rava» = true ∧
     (words.drop 11).take 3 = ["ניתני", "שנטמא", "בשרץ"]) ∧
    (lampDegree m false = 1) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

theorem consequence (m : Bool) :
    (inPassage «rava» = true ∧
     (words.drop 23).take 4 = ["הוי", "אומר", "זה", "מתכת"]) ∧
    (lampDegree true true = 0 ∧ (lampDegree m true = 0 → m = true)) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

end Talmud.MetalLampCorpseOrCreeper
