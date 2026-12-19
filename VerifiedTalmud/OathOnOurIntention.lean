import VerifiedTalmud.Catalog
/-! 25a:1–2. On our intent. Our intent. -/
namespace Talmud.OathOnOurIntention
open Catalog

def paragraph1 : List String := ["אמר", "ליה", "כי", "משתבע", "אדעתא", "דידן", "משתבע", "ואנן", "לא", "מסקינן", "נפשין", "אשומשמני"]
def paragraph2 : List String := ["ועל", "דעתא", "דנפשיה", "לא", "עביד", "איניש", "דמשתבע", "והתניא", "כשהן", "משביעין", "אותו", "אומרים", "לו", "הוי", "יודע", "שלא", "על", "תנאי", "שבלבך", "אנו", "משביעין", "אותך", "אלא", "על", "דעתינו", "ועל", "דעת", "בית", "דין", "לאפוקי", "מאי", "לאו", "לאפוקי", "דאסיק", "להו", "לאיסקונדרי", "ואסיק", "להון", "שמא", "זוזי"]

def words : List String := paragraph1 ++ paragraph2
abbrev ourMind4367 : Bool := true

theorem textualCase  :
    ((words.drop 2).take 5 = ["כי", "משתבע", "אדעתא", "דידן", "משתבע"]) ∧
    (ourMind4367 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 35).take 6 = ["על", "דעתינו", "ועל", "דעת", "בית", "דין"]) ∧
    (ourMind4367 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.OathOnOurIntention
