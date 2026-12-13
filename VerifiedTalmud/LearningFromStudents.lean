import VerifiedTalmud.Catalog
/-! 10a:21. Ravina cites Rabbi’s ranking. Learning from students exceeds learning from teachers even on the weaker reading that compares each group separately. On that reading, being the largest contribution need not mean exceeding the other two contributions combined. -/
namespace Talmud.LearningFromStudents
open Catalog

def words : List String := ["רבינא", "אמר", "כל", "האוהב", "ללמד", "בהמון", "לו", "תבואה", "והיינו", "דאמר", "רבי", "הרבה", "תורה", "למדתי", "מרבותי", "ומחבירי", "יותר", "מהם", "ומתלמידי", "יותר", "מכולן"]

def gains (teachers peers pupils : Nat) := teachers < peers ∧ peers < pupils

def inPassage (p : Person) : Bool :=
  if p = «rabi» then decide ((words.drop 9).take 2 = ["דאמר", "רבי"]) else
  if p = «ravina-(i)» then decide ((words.drop 0).take 1 = ["רבינא"]) else
  false

theorem textualCase (t p s : Nat) :
    (inPassage «rabi» = true ∧
     inPassage «ravina-(i)» = true ∧
     (words.drop 11).take 10 = ["הרבה", "תורה", "למדתי", "מרבותי", "ומחבירי", "יותר", "מהם", "ומתלמידי", "יותר", "מכולן"]) ∧
    (gains t p s → t < s) := by
  refine ⟨by decide, ?_⟩
  unfold gains
  omega

theorem consequence  :
    (inPassage «rabi» = true ∧
     inPassage «ravina-(i)» = true ∧
     (words.drop 2).take 6 = ["כל", "האוהב", "ללמד", "בהמון", "לו", "תבואה"]) ∧
    (gains 2 3 4 ∧ 4 < 2 + 3) := by
  refine ⟨by decide, ?_⟩
  unfold gains
  decide

end Talmud.LearningFromStudents
