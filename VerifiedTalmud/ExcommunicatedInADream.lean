import VerifiedTalmud.Catalog
/-! 8a:8–9. The flags say whether the figure was an agent to excommunicate and to release. Rav Ashi answers Ravina that he was made an agent to excommunicate only, so he cannot release; ten are needed. The first flag is grain, the second straw. As there is no grain without straw, there is no dream without idle matter; so whenever there is grain there is straw. -/
namespace Talmud.ExcommunicatedInADream
open Catalog

def paragraph8 : List String := ["א''ל", "רבינא", "לרב", "אשי", "ידע", "מאן", "שמתיה", "מהו", "דלישרי", "ליה", "אמר", "ליה", "לשמותיה", "שויוה", "שליח", "למישרי", "ליה", "לא", "שויוה", "שליח"]
def paragraph9 : List String := ["אמר", "ליה", "רב", "אחא", "לרב", "אשי", "שמתיה", "ושרו", "ליה", "בחלמיה", "מאי", "א''ל", "כשם", "שאי", "אפשר", "לבר", "בלא", "תבן"]

def words : List String := paragraph8 ++ paragraph9
abbrev mayRelease (agentToBan agentToRelease : Bool) : Bool := agentToRelease
abbrev answeredBy (p : Person) : Person := if p = «ravina-(i)» then «rav-ashi» else p
abbrev dreamPossible (grain straw : Bool) : Bool := !grain || straw

def inPassage (p : Person) : Bool :=
  if p = «ravina-(i)» then decide ((words.drop 1).take 1 = ["רבינא"]) else
  if p = «rav-ashi» then decide ((words.drop 2).take 2 = ["לרב", "אשי"]) else
  false

theorem textualCase  :
    (inPassage «ravina-(i)» = true ∧
     inPassage «rav-ashi» = true ∧
     (words.drop 12).take 8 = ["לשמותיה", "שויוה", "שליח", "למישרי", "ליה", "לא", "שויוה", "שליח"]) ∧
    (mayRelease true false = false ∧ answeredBy «ravina-(i)» = «rav-ashi») := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (s : Bool) :
    (inPassage «ravina-(i)» = true ∧
     inPassage «rav-ashi» = true ∧
     (words.drop 32).take 6 = ["כשם", "שאי", "אפשר", "לבר", "בלא", "תבן"]) ∧
    (dreamPossible true s = s) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.ExcommunicatedInADream
