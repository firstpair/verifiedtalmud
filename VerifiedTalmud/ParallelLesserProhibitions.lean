import VerifiedTalmud.Catalog
/-! 28b:7–8, 28b:9, 28b:26. Compare a proposed joint exception with the ordinary rule. Requiring the configuration on both sides means a single lesser prohibition cannot trigger it. The hypothetical would elevate both lesser prohibitions to the effect of the stricter category. The mishna rejects this extension even where the proposed risk has disappeared. Read the abbreviated citation with the following challenge and reply. Extending a decree for the directly affected woman to her sister is an additional step. -/
namespace Talmud.ParallelLesserProhibitions
open Catalog

def paragraph7 : List String := ["זו", "היא", "שאמרו", "וכו':", "זו", "היא", "למעוטי", "מאי", "למעוטי", "איסור", "מצוה", "לזה", "ואיסור", "מצוה", "לזה"]
def paragraph8 : List String := ["הא", "תו", "ל\"ל", "היינו", "הך", "מה", "לי", "לחד", "מה", "לי", "לתרי"]
def paragraph9 : List String := ["מהו", "דתימא", "כי", "לא", "אמרינן", "אוקי", "איסור", "מצוה", "במקום", "איסור", "ערוה", "היכא", "דאיכא", "למיגזר", "משום", "שני", "אבל", "היכא", "דליכא", "למיגזר", "משום", "שני", "אימא", "להאי", "אוקימנא", "איסור", "מצוה", "במקום", "איסור", "ערוה", "ולהאי", "[אוקימנא]", "איסור", "מצוה", "במקום", "איסור", "ערוה", "ולייבמו", "קמ\"ל"]
def paragraph26 : List String := ["איסור", "מצוה", "כו':"]
def context28bp25 : List String := ["לר\"ש", "איצטריך", "סד\"א", "הואיל", "ואמר", "ר\"ש", "שתי", "אחיות", "לא", "חולצות", "ולא", "מתייבמות", "לגזור", "משום", "ב'", "אחיות", "דעלמא", "קמשמע", "לן:"]
def context29ap1 : List String := ["והא", "א\"ר", "שמעון", "שתי", "אחיות", "לא", "חולצות", "ולא", "מתייבמות"]
def context29ap2 : List String := ["גזירה", "משום", "איסור", "מצוה", "דעלמא"]
def context29ap3 : List String := ["הא", "תינח", "איהי", "אחותה", "מאי", "איכא", "למימר", "גזירה", "אחותה", "משום", "לתא", "דידה"]
def words : List String := paragraph7 ++ paragraph8 ++ paragraph9 ++ paragraph26

def parallelCase (a b extendRule : Bool) := a && b && extendRule

def inPassage (p : Person) : Bool :=
  if p = «shimon-bar-yochai» then decide ((context28bp25.drop 4).take 2 = ["ואמר", "ר\"ש"]) else
  false

theorem oneAndTwo (a e : Bool) :
    ((words.drop 8).take 7 = ["למעוטי", "איסור", "מצוה", "לזה", "ואיסור", "מצוה", "לזה"] ∧
     (words.drop 20).take 6 = ["מה", "לי", "לחד", "מה", "לי", "לתרי"]) ∧
    (parallelCase a false e = false ∧ parallelCase true true e = e) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases e <;> decide

theorem noOtherBrother (risk : Bool) :
    ((words.drop 43).take 5 = ["היכא", "דליכא", "למיגזר", "משום", "שני"]) ∧
    (parallelCase true true (!risk) ≠ parallelCase true true false ↔ risk = false) := by
  refine ⟨by decide, ?_⟩
  cases risk <;> decide

theorem bothSisters (decree extension : Bool) :
    (inPassage «shimon-bar-yochai» = true ∧
     (context29ap1.drop 3).take 6 = ["שתי", "אחיות", "לא", "חולצות", "ולא", "מתייבמות"] ∧
     (context29ap2.drop 0).take 5 = ["גזירה", "משום", "איסור", "מצוה", "דעלמא"] ∧
     (context29ap3.drop 7).take 5 = ["גזירה", "אחותה", "משום", "לתא", "דידה"] ∧
     (words.drop 65).take 3 = ["איסור", "מצוה", "כו':"]) ∧
    ((decree && extension) ≠ decree ↔ decree = true ∧ extension = false) := by
  refine ⟨by decide, ?_⟩
  cases decree <;> cases extension <;> decide

end Talmud.ParallelLesserProhibitions
