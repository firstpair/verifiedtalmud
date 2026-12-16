import VerifiedTalmud.Catalog
/-! 15a:20–21. Compare the mourner with the two groups treated together in the answer. Track only what these clauses state. Haircutting appears in the second answer. Silence in the first clause does not imply permission. -/
namespace Talmud.LaunderingAndTheSeparateHaircutClause
open Catalog

def paragraph20 : List String := ["אבל", "אסור", "בתכבוסת", "דכתיב", "(שמואל", "ב", "יד,", "ב)", "וישלח", "יואב", "תקועה", "ויקח", "משם", "אשה", "חכמה", "ויאמר", "אליה", "התאבלי", "נא", "ולבשי", "נא", "בגדי", "אבל", "ואל", "תסוכי", "שמן", "והיית", "כאשה", "זה", "ימים", "רבים", "מתאבלת", "על", "מת"]
def paragraph21 : List String := ["מנודין", "ומצורעין", "מה", "הן", "בתכבוסת", "ת\"ש", "מנודין", "ומצורעין", "אסורין", "לספר", "ולכבס", "ש\"מ"]

def words : List String := paragraph20 ++ paragraph21
abbrev stated105 (mourner haircut : Bool) := !mourner || !haircut

def inPassage (p : Person) : Bool :=
  if p = «yoav» then decide ((words.drop 9).take 1 = ["יואב"]) else
  false

theorem textualCase (h : Bool) :
    (inPassage «yoav» = true ∧
     (words.drop 0).take 3 = ["אבל", "אסור", "בתכבוסת"] ∧
     (words.drop 8).take 3 = ["וישלח", "יואב", "תקועה"] ∧
     (words.drop 40).take 5 = ["מנודין", "ומצורעין", "אסורין", "לספר", "ולכבס"]) ∧
    ((stated105 true h && stated105 false h) = true ↔ h = false) := by
  refine ⟨by decide, ?_⟩
  cases h <;> decide

theorem consequence (m h : Bool) :
    (inPassage «yoav» = true ∧
     (words.drop 0).take 3 = ["אבל", "אסור", "בתכבוסת"] ∧
     (words.drop 42).take 3 = ["אסורין", "לספר", "ולכבס"]) ∧
    (stated105 m h = false ↔ m = true ∧ h = true) := by
  refine ⟨by decide, ?_⟩
  cases m <;> cases h <;> decide

end Talmud.LaunderingAndTheSeparateHaircutClause
