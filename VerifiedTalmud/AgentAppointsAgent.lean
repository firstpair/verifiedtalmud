import VerifiedTalmud.Catalog
/-! 41a:9–11. The baraita reads three rules: the husband appoints an agent, the wife appoints an agent, and an agent appoints an agent. Divorce allows agency; betrothal gets it only through the juxtaposition of becoming married with leaving a marriage. The flags mark divorce, betrothal and the juxtaposition. -/
namespace Talmud.AgentAppointsAgent
open Catalog

def paragraph9 : List String := ["שליחות", "מנלן", "דתניא", "(דברים", "כד,", "א)", "ושלח", "מלמד", "שהוא", "עושה", "שליח"]
def paragraph10 : List String := ["ושלחה", "מלמד", "שהיא", "עושה", "שליח", "ושלח", "ושלחה", "מלמד", "שהשליח", "עושה", "שליח"]
def paragraph11 : List String := ["אשכחן", "בגירושין", "בקידושין", "מנלן", "וכ\"ת", "דיליף", "מגירושין", "מה", "לגירושין", "שכן", "ישנן", "בעל", "כרחה", "אמר", "קרא", "(דברים", "כד,", "ב)", "ויצאה", "והיתה", "מקיש", "הויה", "ליציאה", "מה", "יציאה", "משוי", "שליח", "אף", "הויה", "נמי", "משוי", "שליח"]

def words : List String := paragraph9 ++ paragraph10 ++ paragraph11
abbrev agencyRules (husband wife agentsAgent : Nat) : Nat := husband + wife + agentsAgent
abbrev mayAppoint (divorce betrothal hekesh : Bool) := divorce || (betrothal && hekesh)

theorem textualCase (a b c : Nat) :
    ((words.drop 18).take 4 = ["מלמד", "שהשליח", "עושה", "שליח"]) ∧
    (agencyRules 1 1 1 = 3 ∧ agencyRules a b c = c + b + a) := by
  refine ⟨by decide, ?_⟩
  unfold agencyRules
  omega

theorem consequence (b h : Bool) :
    ((words.drop 42).take 3 = ["מקיש", "הויה", "ליציאה"]) ∧
    (mayAppoint false true h = h ∧ mayAppoint true b h = true) := by
  refine ⟨by decide, ?_⟩
  cases b <;> cases h <;> decide

end Talmud.AgentAppointsAgent
