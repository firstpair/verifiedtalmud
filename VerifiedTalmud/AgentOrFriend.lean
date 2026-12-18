import VerifiedTalmud.Catalog
/-! 59a:2–3. The flag says whether he is an appointed agent. One might think only an agent is a deceiver. One might think an agent’s betrothal elsewhere is valid. -/
namespace Talmud.AgentOrFriend
open Catalog

def paragraph2 : List String := ["הכא", "רבותא", "קמ\"ל", "והתם", "רבותא", "קמ\"ל", "הכא", "רבותא", "קמ\"ל", "דאי", "תנא", "שלוחו", "הוה", "אמינא", "שלוחו", "הוא", "דהוי", "רמאי", "דסמכה", "דעתיה", "סבר", "עבד", "לי", "שליחותי", "אבל", "חבירו", "דלא", "סמכה", "דעתיה", "אימא", "לא", "ליהוי", "רמאי"]
def paragraph3 : List String := ["התם", "רבותא", "קמ\"ל", "דאי", "תנא", "האומר", "לחבירו", "הוה", "אמינא", "חבירו", "הוא", "דכי", "קדשה", "במקום", "אחר", "אינה", "מקודשת", "דסבר", "לא", "טרח", "אבל", "שלוחו", "דטרח", "אימא", "מראה", "מקום", "הוא", "לו", "קמ\"ל"]

def words : List String := paragraph2 ++ paragraph3
abbrev deceiver2274 (agent : Bool) := agent
abbrev betrothedElsewhere2274 (agent : Bool) := agent

theorem textualCase  :
    ((words.drop 24).take 9 = ["אבל", "חבירו", "דלא", "סמכה", "דעתיה", "אימא", "לא", "ליהוי", "רמאי"]) ∧
    (deceiver2274 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 53).take 8 = ["אבל", "שלוחו", "דטרח", "אימא", "מראה", "מקום", "הוא", "לו"]) ∧
    (betrothedElsewhere2274 true = true ∧ betrothedElsewhere2274 false = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.AgentOrFriend
