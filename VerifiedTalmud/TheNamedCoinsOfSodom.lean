import VerifiedTalmud.Catalog
/-! 109b:7. One marked coin per donor gives n coins from n donors before reclamation. The story distinguishes nominal gifts from access to food. The name on each coin allows its giver to recover it. Full reclamation leaves no net gift. -/
namespace Talmud.TheNamedCoinsOfSodom
open Catalog

def words : List String := ["כי", "הוה", "מתרמי", "להו", "עניא", "יהבו", "ליה", "כל", "חד", "וחד", "דינרא", "וכתיב", "שמיה", "עליה", "וריפתא", "לא", "הוו", "ממטי", "ליה", "כי", "הוה", "מית", "אתי", "כל", "חד", "וחד", "שקיל", "דידיה"]

abbrev net470 (offered reclaimed : Nat) := offered - reclaimed

theorem textualCase (n : Nat) :
    ((words.drop 5).take 9 = ["יהבו", "ליה", "כל", "חד", "וחד", "דינרא", "וכתיב", "שמיה", "עליה"] ∧
     (words.drop 14).take 5 = ["וריפתא", "לא", "הוו", "ממטי", "ליה"]) ∧
    (net470 n 0 = n) := by
  refine ⟨by decide, ?_⟩
  unfold net470
  omega

theorem consequence (n : Nat) :
    ((words.drop 19).take 9 = ["כי", "הוה", "מית", "אתי", "כל", "חד", "וחד", "שקיל", "דידיה"]) ∧
    (net470 n n = 0) := by
  refine ⟨by decide, ?_⟩
  unfold net470
  omega

end Talmud.TheNamedCoinsOfSodom
