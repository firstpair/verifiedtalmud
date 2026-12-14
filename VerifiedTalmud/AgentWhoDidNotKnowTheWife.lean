import VerifiedTalmud.Catalog
/-! 29b:9. The first flag says the agent knows her, the second that he passes the bill to Abba bar Minyumi, who does. Abba bar Minyumi is the catalog’s Abba bar Marta, whom the Talmud elsewhere identifies with him. They told him to hand over the matter before them, so the bill would reach Abba bar Minyumi; delivery fails only if neither he nor anyone who knows her brings it. -/
namespace Talmud.AgentWhoDidNotKnowTheWife
open Catalog

def words : List String := ["ההוא", "גברא", "דשדר", "לה", "גיטא", "לדביתהו", "אמר", "שליח", "לא", "ידענא", "לה", "אמר", "ליה", "זיל", "יהביה", "לאבא", "בר", "מניומי", "דאיהו", "ידע", "לה", "וליזיל", "וליתביה", "ניהלה", "אתא", "ולא", "אשכח", "לאבא", "בר", "מניומי", "אשכחיה", "לרבי", "אבהו", "ורבי", "חנינא", "בר", "פפא", "ור'", "יצחק", "נפחא", "ויתיב", "רב", "ספרא", "גבייהו", "אמרו", "ליה", "מסור", "מילך", "קמי", "דידן", "דכי", "ייתי", "אבא", "בר", "מניומי", "ניתביניה", "ליה", "וליזיל", "וליתביניה", "לה"]

abbrev deliverable (agentKnowsHer throughKnower : Bool) : Bool := agentKnowsHer || throughKnower

def inPassage (p : Person) : Bool :=
  if p = «abba-b-marta» then decide ((words.drop 15).take 3 = ["לאבא", "בר", "מניומי"]) else
  if p = «rabbi-abahu» then decide ((words.drop 31).take 2 = ["לרבי", "אבהו"]) else
  if p = «rabbi-hanina-b-pappa» then decide ((words.drop 33).take 4 = ["ורבי", "חנינא", "בר", "פפא"]) else
  if p = «rabbi-yitzhak-nappaha» then decide ((words.drop 38).take 2 = ["יצחק", "נפחא"]) else
  if p = «rav-safra» then decide ((words.drop 41).take 2 = ["רב", "ספרא"]) else
  false

theorem textualCase  :
    (inPassage «abba-b-marta» = true ∧
     inPassage «rabbi-abahu» = true ∧
     inPassage «rabbi-hanina-b-pappa» = true ∧
     inPassage «rabbi-yitzhak-nappaha» = true ∧
     inPassage «rav-safra» = true ∧
     (words.drop 13).take 8 = ["זיל", "יהביה", "לאבא", "בר", "מניומי", "דאיהו", "ידע", "לה"]) ∧
    (deliverable false true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (a b : Bool) :
    (inPassage «abba-b-marta» = true ∧
     inPassage «rabbi-abahu» = true ∧
     inPassage «rabbi-hanina-b-pappa» = true ∧
     inPassage «rabbi-yitzhak-nappaha» = true ∧
     inPassage «rav-safra» = true ∧
     (words.drop 46).take 4 = ["מסור", "מילך", "קמי", "דידן"]) ∧
    (deliverable a b = false ↔ (a = false ∧ b = false)) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

end Talmud.AgentWhoDidNotKnowTheWife
