import VerifiedTalmud.Catalog
/-! 56a:16–17. The hirer invokes independent responsibility. The silent witness invokes uncertainty about whether the litigant would have admitted the claim. Fix both factual premises and compare hypothetical acceptance with the teaching that rejects the defenses. This tests only heavenly liability. -/
namespace Talmud.TwoDefensesAboutWitnesses
open Catalog

def paragraph16 : List String := ["והשוכר", "עדי", "שקר", "נמי", "מהו", "דתימא", "לימא", "דברי", "הרב", "ודברי", "התלמיד", "דברי", "מי", "שומעין", "ובדיני", "שמים", "נמי", "לא", "ליחייב", "קמ\"ל"]
def paragraph17 : List String := ["והיודע", "עדות", "לחבירו", "ואינו", "מעיד", "לו", "נמי", "מהו", "דתימא", "מי", "יימר", "דכי", "הוה", "(אתינא)", "מסהדינא", "ליה", "הוה", "מודה", "דלמא", "הוה", "משתבע", "לשקרא", "ובדיני", "שמים", "נמי", "לא", "ליחייב", "קמ\"ל:"]

def words : List String := paragraph16 ++ paragraph17
abbrev proposedExcuse (hired independent uncertain : Bool) := if hired then independent else uncertain

theorem textualCase (i u : Bool) :
    ((words.drop 7).take 7 = ["דברי", "הרב", "ודברי", "התלמיד", "דברי", "מי", "שומעין"] ∧
     (words.drop 38).take 4 = ["דלמא", "הוה", "משתבע", "לשקרא"]) ∧
    (proposedExcuse true i u ≠ proposedExcuse false i u ↔ i ≠ u) := by
  refine ⟨by decide, ?_⟩
  cases i <;> cases u <;> decide

theorem consequence (h accept : Bool) :
    ((words.drop 14).take 6 = ["ובדיני", "שמים", "נמי", "לא", "ליחייב", "קמ\"ל"] ∧
     (words.drop 42).take 6 = ["ובדיני", "שמים", "נמי", "לא", "ליחייב", "קמ\"ל:"]) ∧
    ((proposedExcuse h true true && accept) = false ↔ accept = false) := by
  refine ⟨by decide, ?_⟩
  cases h <;> cases accept <;> decide

end Talmud.TwoDefensesAboutWitnesses
