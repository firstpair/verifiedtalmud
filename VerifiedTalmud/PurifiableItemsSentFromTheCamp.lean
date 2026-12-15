import VerifiedTalmud.Catalog
/-! 28b:15–16. The flags mark that the item can be purified in a ritual bath and that it is earthenware. The verse covers whatever has purification in a ritual bath, which excludes earthenware. Rav, whose ruling is discussed, appears only as כדרב and is left unnamed. The flags mark that the impurity issues from the body and that it is another kind of impurity. “From male” is read as impurity that issues from a male, so the exclusion concerns only that kind. -/
namespace Talmud.PurifiableItemsSentFromTheCamp
open Catalog

def paragraph15 : List String := ["ואימא", "כוליה", "לכדרב", "הוא", "דאתא", "אם", "כן", "נכתוב", "זכר", "ונקבה", "מאי", "מזכר", "ועד", "נקבה", "עד", "כל", "דבר", "שיש", "לו", "טהרה", "במקוה"]
def paragraph16 : List String := ["אי", "הכי", "כי", "איטמי", "בשאר", "טומאות", "לא", "לישלחו", "אמר", "קרא", "מזכר", "מטומאה", "הפורשת", "מן", "הזכר"]

def words : List String := paragraph15 ++ paragraph16
abbrev coveredByVerse (purifiable earthenware : Bool) : Bool := purifiable && !earthenware
abbrev sentForIssue (issuesFromBody otherImpurity : Bool) : Bool := issuesFromBody && !otherImpurity

theorem textualCase (p e : Bool) :
    ((words.drop 14).take 7 = ["עד", "כל", "דבר", "שיש", "לו", "טהרה", "במקוה"]) ∧
    (coveredByVerse p e = true → p = true ∧ e = false) := by
  refine ⟨by decide, ?_⟩
  cases p <;> cases e <;> decide

theorem consequence (f o : Bool) :
    ((words.drop 32).take 4 = ["מטומאה", "הפורשת", "מן", "הזכר"]) ∧
    (sentForIssue f o = true → o = false) := by
  refine ⟨by decide, ?_⟩
  cases f <;> cases o <;> decide

end Talmud.PurifiableItemsSentFromTheCamp
