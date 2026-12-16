import VerifiedTalmud.Catalog
/-! 21a:1–2. The baraita admits sitting, standing and reclining. Model the posture test alone. The reply contrasts the grammatical form in the first verse with Job’s arising and rending. Under the stated standing requirement the cases diverge for both other postures. -/
namespace Talmud.StandingInTheTwoProofTexts
open Catalog

def paragraph1 : List String := ["אלא", "מעתה", "(דברים", "כה,", "ח)", "ועמד", "ואמר", "לא", "חפצתי", "לקחתה", "ה\"נ", "והא", "תניא", "בין", "יושב", "בין", "עומד", "בין", "מוטה"]
def paragraph2 : List String := ["א\"ל", "התם", "לא", "כתיב", "ויעמד", "ויאמר", "הכא", "כתיב", "ויקם", "ויקרע"]

def words : List String := paragraph1 ++ paragraph2
inductive Posture180 where | seated | standing | reclining deriving DecidableEq
abbrev permitted180 (rending : Bool) (p : Posture180) := !rending || p == .standing

theorem textualCase (p : Posture180) :
    ((words.drop 5).take 5 = ["ועמד", "ואמר", "לא", "חפצתי", "לקחתה"] ∧
     (words.drop 13).take 6 = ["בין", "יושב", "בין", "עומד", "בין", "מוטה"]) ∧
    (permitted180 false p = true) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

theorem consequence (p : Posture180) :
    ((words.drop 20).take 9 = ["התם", "לא", "כתיב", "ויעמד", "ויאמר", "הכא", "כתיב", "ויקם", "ויקרע"]) ∧
    (permitted180 false p ≠ permitted180 true p ↔ p ≠ .standing) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

end Talmud.StandingInTheTwoProofTexts
