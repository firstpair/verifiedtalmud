import VerifiedTalmud.Catalog
/-! 63b:13–14. Compare the two allocations of the verses. If one concerns the thief and one the bailee, no verse is left over for this exclusion. The second reading uses the spare verse for the loss claim. The question here leaves the alternative use of the article open. -/
namespace Talmud.TheArticleAndTheSurplusVerse
open Catalog

def paragraph13 : List String := ["ולמאן", "דאמר", "חד", "בגנב", "וחד", "בטוען", "טענת", "גנב", "דלא", "מייתר", "למעוטי", "טענת", "אבד", "מנא", "ליה", "מגנב", "הגנב"]
def paragraph14 : List String := ["ולמאן", "דאמר", "תרוייהו", "בטוען", "טענת", "גנב", "דמיעט", "ליה", "טוען", "טענת", "אבד", "גנב", "הגנב", "מאי", "דריש", "ביה"]

def words : List String := paragraph13 ++ paragraph14
inductive Reading1252 where
  | article | extraVerse
  deriving DecidableEq
open Reading1252
abbrev exclusion1252 (bothAboutBailee : Bool) := if bothAboutBailee then extraVerse else article
abbrev unresolved1252 (bothAboutBailee : Bool) := exclusion1252 bothAboutBailee ≠ article

theorem textualCase (b : Bool) :
    ((words.drop 2).take 6 = ["חד", "בגנב", "וחד", "בטוען", "טענת", "גנב"] ∧
     (words.drop 10).take 7 = ["למעוטי", "טענת", "אבד", "מנא", "ליה", "מגנב", "הגנב"]) ∧
    (exclusion1252 b = article ↔ b = false) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

theorem consequence (b : Bool) :
    ((words.drop 19).take 14 = ["תרוייהו", "בטוען", "טענת", "גנב", "דמיעט", "ליה", "טוען", "טענת", "אבד", "גנב", "הגנב", "מאי", "דריש", "ביה"]) ∧
    (unresolved1252 b ↔ b = true) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

end Talmud.TheArticleAndTheSurplusVerse
