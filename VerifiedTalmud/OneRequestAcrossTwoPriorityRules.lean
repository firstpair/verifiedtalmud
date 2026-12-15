import VerifiedTalmud.Catalog
/-! 64a:8–11. Assume that the continuing bond causes the difficulty alleged. Refusing either request leaves the same bond in place. The resolution holds the request fixed and varies the earlier and later teachings in light of the change in intention. -/
namespace Talmud.OneRequestAcrossTwoPriorityRules
open Catalog

def paragraph8 : List String := ["מאי", "שנא", "לייבם", "דלא", "דאמרינן", "ליה", "זיל", "ונסיב", "איתתא", "אחריתי", "לחלוץ", "נמי", "נימא", "ליה", "זיל", "ונסיב", "איתתא", "אחריתי"]
def paragraph9 : List String := ["אלא", "דאמר", "כיון", "דאגידא", "בי", "לא", "קא", "יהבו", "לי", "אחריתי"]
def paragraph10 : List String := ["הכא", "נמי", "כיון", "דאגידא", "בי", "לא", "קא", "יהבו", "לי", "אחריתי", "אלא", "אידי", "ואידי", "שתבע", "לייבם", "ולא", "קשיא", "כאן", "כמשנה", "ראשונה", "כאן", "כמשנה", "אחרונה"]
def paragraph11 : List String := ["דתנן", "מצות", "יבום", "קודמת", "למצות", "חליצה", "בראשונה", "שהיו", "מתכוונין", "לשום", "מצוה", "עכשיו", "שאין", "מתכוונין", "לשום", "מצוה", "אמרו", "מצות", "חליצה", "קודמת", "למצות", "יבום:"]

def words : List String := paragraph8 ++ paragraph9 ++ paragraph10 ++ paragraph11
inductive Request where | marry | release deriving DecidableEq
open Request
abbrev obstruction (bound : Bool) (_r : Request) := bound
abbrev preferred (earlier : Bool) := if earlier then marry else release

theorem textualCase (b : Bool) :
    ((words.drop 20).take 8 = ["כיון", "דאגידא", "בי", "לא", "קא", "יהבו", "לי", "אחריתי"] ∧
     (words.drop 28).take 10 = ["הכא", "נמי", "כיון", "דאגידא", "בי", "לא", "קא", "יהבו", "לי", "אחריתי"]) ∧
    (obstruction b marry = obstruction b release ∧ obstruction true release = true) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

theorem consequence (e : Bool) :
    ((words.drop 38).take 5 = ["אלא", "אידי", "ואידי", "שתבע", "לייבם"] ∧
     (words.drop 52).take 5 = ["מצות", "יבום", "קודמת", "למצות", "חליצה"] ∧
     (words.drop 68).take 5 = ["מצות", "חליצה", "קודמת", "למצות", "יבום:"]) ∧
    (preferred e = marry ↔ e = true) := by
  refine ⟨by decide, ?_⟩
  cases e <;> decide

end Talmud.OneRequestAcrossTwoPriorityRules
