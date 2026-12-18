import VerifiedTalmud.Catalog
/-! 30a:9. Rava’s exchange with Abaye at 30a:7 continues here. The objection takes the handful as one act containing both intentions. Compare the proposed single act with the distinction between the meal and incense portions in the reply at 30a:10. -/
namespace Talmud.TheHandfulAsAChallenge
open Catalog

def words : List String := ["הרי", "קמיצה", "דלכי", "לחצות", "דמי", "ופליגי"]

def context30ap7 : List String := ["אמר", "רבא", "לאביי", "לדידך", "דאמרת", "בהא", "ודאי", "מודה", "רבי", "מאיר", "הרי", "שחיטה", "דלכי", "לחצות", "דמי", "ופליגי"]
abbrev challenge2103 (oneAct dispute : Bool) := oneAct && dispute
def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((context30ap7.drop 1).take 1 = ["רבא"]) else
  if p = «abaye» then decide ((context30ap7.drop 2).take 1 = ["לאביי"]) else
  false

theorem textualCase (a d : Bool) :
    (inPassage «rava» = true ∧
     inPassage «abaye» = true ∧
     (words.drop 0).take 6 = ["הרי", "קמיצה", "דלכי", "לחצות", "דמי", "ופליגי"]) ∧
    (challenge2103 a d ≠ d ↔ a = false ∧ d = true) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases d <;> decide

theorem consequence (d : Bool) :
    (inPassage «rava» = true ∧
     inPassage «abaye» = true ∧
     (words.drop 0).take 6 = ["הרי", "קמיצה", "דלכי", "לחצות", "דמי", "ופליגי"]) ∧
    (challenge2103 true d ≠ challenge2103 false d ↔ d = true) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

end Talmud.TheHandfulAsAChallenge
