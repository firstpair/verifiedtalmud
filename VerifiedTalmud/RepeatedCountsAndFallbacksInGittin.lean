import VerifiedTalmud.Catalog
/-! 69b:15–17. Count the two phrases of the historical text. No claim about efficacy or safety is made. After three occurrences of the word for drops, the two fallback clauses repeat a four-word ending. The aligned edition reads the repeated דומה as a description of mother and daughter. -/
namespace Talmud.RepeatedCountsAndFallbacksInGittin
open Catalog

def paragraph15 : List String := ["לשיגרונא", "ליתי", "פתיא", "דמוניני", "וניגנדריה", "שיתין", "זימני", "אהא", "מטחתיה", "ושיתין", "זימני", "אהא", "מטחתיה"]
def paragraph16 : List String := ["לצמירתא", "ניתי", "תלת", "ניטופייתא", "מישחא", "דכופרא", "ותלת", "ניטופייתא", "איצרא", "דכרתי", "ותלת", "ניטופייתא", "דחמרא", "נקידא", "ולישדי", "ליה", "לאיש", "באמה", "ולאשה", "באותו", "מקום"]
def paragraph17 : List String := ["ואי", "לא", "ליתי", "אונא", "דזיקא", "ולתלי", "ליה", "לאיש", "באמה", "ולאשה", "בדדין", "ואי", "לא", "ליתי", "חוטא", "דזהוריתא", "דשדתיה", "דומה", "בת", "דומה", "וליתלי", "ליה", "לאיש", "באמה", "ולאשה", "בדדין"]

def words : List String := paragraph15 ++ paragraph16 ++ paragraph17
abbrev pairedCount (left right : Nat) := left = right ∧ left + right = 120
abbrev ending := paragraph17.reverse.take 4

theorem textualCase (a b : Nat) :
    ((words.drop 5).take 8 = ["שיתין", "זימני", "אהא", "מטחתיה", "ושיתין", "זימני", "אהא", "מטחתיה"]) ∧
    (pairedCount a b ↔ a = 60 ∧ b = 60) := by
  refine ⟨by decide, ?_⟩
  unfold pairedCount
  omega

theorem consequence  :
    ((words.drop 15).take 4 = ["תלת", "ניטופייתא", "מישחא", "דכופרא"] ∧
     (words.drop 34).take 5 = ["ואי", "לא", "ליתי", "אונא", "דזיקא"] ∧
     (words.drop 45).take 5 = ["ואי", "לא", "ליתי", "חוטא", "דזהוריתא"] ∧
     (words.drop 51).take 3 = ["דומה", "בת", "דומה"]) ∧
    (paragraph16.count "ניטופייתא" = 3 ∧ paragraph17.count "ואי" = 2 ∧ paragraph17.count "דומה" = 2 ∧ ending = (paragraph17.take 11).reverse.take 4) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.RepeatedCountsAndFallbacksInGittin
