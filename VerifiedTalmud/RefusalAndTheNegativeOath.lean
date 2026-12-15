import VerifiedTalmud.Catalog
/-! 20a:1–3. Compare ordinary speech with the combined circumstance of urging and repeated refusal. Read the negative as intentional, excluding the proposed slip of the tongue. -/
namespace Talmud.RefusalAndTheNegativeOath
open Catalog

def paragraph1 : List String := ["מסרבין", "בו", "לאכול"]
def paragraph2 : List String := ["מתניתין", "בשאין", "מסרבין", "בו", "לאכול", "ברייתא", "במסרבין", "בו", "לאכול", "וקאמר", "לא", "אכילנא", "ולא", "אכילנא", "דכי", "קא", "משתבע", "הכי", "קאמר", "שבועה", "שלא", "אוכל"]
def paragraph3 : List String := ["רב", "אשי", "אמר", "תני", "שבועה", "שאי", "אוכל", "לך", "אי", "הכי", "מאי", "למימרא", "מהו", "דתימא", "לישניה", "דאיתקילא", "ליה", "קמ\"ל:"]

def words : List String := paragraph1 ++ paragraph2 ++ paragraph3
abbrev forbidsEating (negative urgedAndRefused : Bool) := negative || urgedAndRefused

def inPassage (p : Person) : Bool :=
  if p = «rav-ashi» then decide ((words.drop 25).take 2 = ["רב", "אשי"]) else
  false

theorem textualCase (u : Bool) :
    (inPassage «rav-ashi» = true ∧
     (words.drop 3).take 5 = ["מתניתין", "בשאין", "מסרבין", "בו", "לאכול"] ∧
     (words.drop 12).take 5 = ["וקאמר", "לא", "אכילנא", "ולא", "אכילנא"] ∧
     (words.drop 22).take 3 = ["שבועה", "שלא", "אוכל"]) ∧
    (forbidsEating false u = true ↔ u = true) := by
  refine ⟨by decide, ?_⟩
  cases u <;> decide

theorem consequence (u : Bool) :
    (inPassage «rav-ashi» = true ∧
     (words.drop 25).take 8 = ["רב", "אשי", "אמר", "תני", "שבועה", "שאי", "אוכל", "לך"] ∧
     (words.drop 37).take 6 = ["מהו", "דתימא", "לישניה", "דאיתקילא", "ליה", "קמ\"ל:"]) ∧
    (forbidsEating true u = true ∧ forbidsEating true u = forbidsEating false true) := by
  refine ⟨by decide, ?_⟩
  cases u <;> decide

end Talmud.RefusalAndTheNegativeOath
