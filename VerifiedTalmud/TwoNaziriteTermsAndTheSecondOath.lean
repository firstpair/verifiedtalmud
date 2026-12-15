import VerifiedTalmud.Catalog
/-! 27b:16–17. Begin with two nazirite terms and one completed term. Dissolution removes one obligation while preserving credit for the term counted. Count operative obligations before any release. A second nazirite term already binds independently, unlike the repeated oath under discussion. -/
namespace Talmud.TwoNaziriteTermsAndTheSecondOath
open Catalog

def paragraph16 : List String := ["לימא", "מסייעא", "ליה", "מי", "שנדר", "ב'", "נזירות", "ומנה", "ראשונה", "והפריש", "עליה", "קרבן", "ואח\"כ", "נשאל", "על", "הראשונה", "עלתה", "לו", "שניה", "בראשונה"]
def paragraph17 : List String := ["הכי", "השתא", "התם", "נזירות", "מיהא", "איתא", "דכי", "מני", "לראשונה", "בעי", "מיהדר", "מימנא", "לשניה", "בלא", "שאלה", "הכא", "שבועה", "שניה", "מי", "איתא", "כלל"]

def words : List String := paragraph16 ++ paragraph17
abbrev activeWithoutRelease (nazirite : Bool) : Nat := if nazirite then 2 else 1
abbrev uncounted (released : Bool) : Nat := (if released then 1 else 2) - 1

theorem textualCase  :
    ((words.drop 13).take 7 = ["נשאל", "על", "הראשונה", "עלתה", "לו", "שניה", "בראשונה"]) ∧
    (uncounted true = 0 ∧ uncounted false = 1) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (n : Bool) :
    ((words.drop 23).take 3 = ["נזירות", "מיהא", "איתא"] ∧
     (words.drop 35).take 6 = ["הכא", "שבועה", "שניה", "מי", "איתא", "כלל"]) ∧
    (activeWithoutRelease n = 2 ↔ n = true) := by
  refine ⟨by decide, ?_⟩
  cases n <;> decide

end Talmud.TwoNaziriteTermsAndTheSecondOath
