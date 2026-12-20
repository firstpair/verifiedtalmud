import VerifiedTalmud.Catalog
/-! 33a:4. For the reply to Rav Naḥman’s inference model matched forms plus the two explicitly crossed cases. Either form then permits either kind of signer, as Rav Sheshet can argue. Keep two witnesses, allow a variable number of judges. Because the wording test concerns roles alone, three judges give a counterexample to inferring numerical equality from the two permitted forms. -/
namespace Talmud.SignaturesAndFormOfTheProzbul
open Catalog

def words : List String := ["ל\"ל", "למיתנא", "דיינים", "ל\"ל", "למיתנא", "עדים", "הא", "קמ\"ל", "דלא", "שנא", "כתוב", "בלשון", "דיינים", "וחתמי", "עדים", "ולא", "שנא", "כתוב", "בלשון", "עדים", "וחתמי", "דיינים:"]
def context33ap3 : List String := ["אמר", "רב", "נחמן", "מנא", "אמינא", "לה", "דתנן", "הדיינים", "חותמין", "למטה", "או", "העדים", "מאי", "לאו", "דיינים", "דומיא", "דעדים", "מה", "עדים", "שנים", "אף", "דיינים", "נמי", "שנים", "ורב", "ששת", "מידי", "איריא", "הא", "כדאיתא", "והא", "כדאיתא"]


def allowed (judgeForm judgesSign : Bool) := judgeForm == judgesSign || (judgeForm && !judgesSign) || (!judgeForm && judgesSign)
def count (judgeCount : Nat) (areJudges : Bool) := if areJudges then judgeCount else 2

def inPassage (p : Person) : Bool :=
  if p = «rav-nachman-b-yaakov» then decide ((context33ap3.drop 0).take 3 = ["אמר", "רב", "נחמן"]) else
  if p = «rav-sheshet» then decide ((context33ap3.drop 24).take 2 = ["ורב", "ששת"]) else
  false

theorem crossed (j : Bool) :
    (inPassage «rav-nachman-b-yaakov» = true ∧
     inPassage «rav-sheshet» = true ∧
     (words.drop 8).take 7 = ["דלא", "שנא", "כתוב", "בלשון", "דיינים", "וחתמי", "עדים"] ∧
     (words.drop 15).take 7 = ["ולא", "שנא", "כתוב", "בלשון", "עדים", "וחתמי", "דיינים:"]) ∧
    ([true,false].filter (allowed j) = [true,false] ∧ allowed j (!j) = true) := by
  refine ⟨by decide, ?_⟩
  cases j <;> decide

theorem number (n : Nat) :
    (inPassage «rav-nachman-b-yaakov» = true ∧
     inPassage «rav-sheshet» = true ∧
     (context33ap3.drop 17).take 7 = ["מה", "עדים", "שנים", "אף", "דיינים", "נמי", "שנים"] ∧
     (words.drop 0).take 6 = ["ל\"ל", "למיתנא", "דיינים", "ל\"ל", "למיתנא", "עדים"]) ∧
    ((count n true = count n false ↔ n = 2) ∧ count 3 true ≠ count 3 false) := by
  refine ⟨by decide, ?_⟩
  simp [count]

end Talmud.SignaturesAndFormOfTheProzbul
