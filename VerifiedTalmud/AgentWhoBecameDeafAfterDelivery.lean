import VerifiedTalmud.Catalog
/-! 9a:10–11. The first flag says the agent is a deaf-mute, the second that he delivered it while competent. A deaf-mute is unfit to bring a bill of divorce. He gave her the bill while competent and became deaf before he could make the declaration, so the delivery stands. -/
namespace Talmud.AgentWhoBecameDeafAfterDelivery
open Catalog

def paragraph10 : List String := ["גמ׳", "מאי", "אינו", "יכול", "לומר", "אילימא", "חרש", "חרש", "בר", "אתויי", "גיטא", "הוא", "והתנן", "הכל", "כשרין", "להביא", "את", "הגט", "חוץ", "מחרש", "שוטה", "וקטן"]
def paragraph11 : List String := ["אמר", "רב", "יוסף", "הכא", "במאי", "עסקינן", "כגון", "שנתנו", "לה", "כשהוא", "פיקח", "ולא", "הספיק", "לומר", "בפני", "נכתב", "ובפני", "נחתם", "עד", "שנתחרש:"]

def words : List String := paragraph10 ++ paragraph11
abbrev validAgent (deaf gaveWhileCompetent : Bool) : Bool := !deaf || gaveWhileCompetent

def inPassage (p : Person) : Bool :=
  if p = «rav-yosef-b-chiyya» then decide ((words.drop 23).take 2 = ["רב", "יוסף"]) else
  false

theorem textualCase (g : Bool) :
    (inPassage «rav-yosef-b-chiyya» = true ∧
     (words.drop 13).take 9 = ["הכל", "כשרין", "להביא", "את", "הגט", "חוץ", "מחרש", "שוטה", "וקטן"]) ∧
    (validAgent true false = false ∧ validAgent false g = true) := by
  refine ⟨by decide, ?_⟩
  cases g <;> decide

theorem consequence (g : Bool) :
    (inPassage «rav-yosef-b-chiyya» = true ∧
     (words.drop 28).take 5 = ["כגון", "שנתנו", "לה", "כשהוא", "פיקח"]) ∧
    (validAgent true g = g) := by
  refine ⟨by decide, ?_⟩
  cases g <;> decide

end Talmud.AgentWhoBecameDeafAfterDelivery
