import VerifiedTalmud.Catalog
/-! 31a:7, 31a:8. The ancestors may have bought from the opponent’s ancestors. An earlier conversation outside court also leaves the litigant free to present the case. Both survive even the narrower position opposed to Ulla. Adopt Ulla’s broader rule for an immediate revision in court. Retain his exclusions for outright contradiction and returning after suspected coaching. -/
namespace Talmud.ExplainingTheAncestralClaim
open Catalog

def paragraph7 : List String := ["ומודו", "נהרדעי", "היכא", "דאמר", "ליה", "של", "אבותי", "שלקחוה", "מאבותיך", "דחוזר", "וטוען", "והיכא", "דאישתעי", "מילי", "אבראי", "ולא", "טען", "ואתא", "לבי", "דינא", "וטען", "דחוזר", "וטוען", "מאי", "טעמא", "עביד", "איניש", "דלא", "מגלי", "טענתיה", "אלא", "לבי", "דינא"]
def paragraph8 : List String := ["אמר", "אמימר", "אנא", "נהרדעא", "אנא", "וסבירא", "לי", "דטוען", "וחוזר", "וטוען", "והלכתא", "טוען", "וחוזר", "וטוען:"]
def context31ap5 : List String := ["טוען", "וחוזר", "וטוען", "או", "אין", "טוען", "וחוזר", "וטוען", "עולא", "אמר", "טוען", "וחוזר", "וטוען", "נהרדעי", "אמרי", "אינו", "טוען", "וחוזר", "וטוען"]
def context31ap6 : List String := ["ומודי", "עולא", "היכא", "דא\"ל", "של", "אבותי", "ולא", "של", "אבותיך", "דאינו", "טוען", "וחוזר", "וטוען", "והיכא", "דהוה", "קאי", "בי", "דינא", "ולא", "טען", "ואתא", "מאבראי", "וטען", "אינו", "חוזר", "וטוען", "מאי", "טעמא", "טענתיה", "אגמריה"]
def words : List String := paragraph7 ++ paragraph8

def permit (broad outside clarification contradiction coached : Bool) :=
  outside || (!contradiction && !coached && (broad || clarification))

def inPassage (p : Person) : Bool :=
  if p = «ulla» then decide ((context31ap5.drop 8).take 2 = ["עולא", "אמר"]) else
  if p = «amemar» then decide ((words.drop 33).take 2 = ["אמר", "אמימר"]) else
  false

theorem commonCases (broad detail : Bool) :
    (inPassage «ulla» = true ∧
     (words.drop 5).take 4 = ["של", "אבותי", "שלקחוה", "מאבותיך"] ∧
     (words.drop 25).take 8 = ["עביד", "איניש", "דלא", "מגלי", "טענתיה", "אלא", "לבי", "דינא"]) ∧
    (permit broad false true false false = true ∧ permit broad true detail false false = true) := by
  refine ⟨by decide, ?_⟩
  cases broad <;> cases detail <;> decide

theorem ameimar (clash coached : Bool) :
    (inPassage «ulla» = true ∧
     inPassage «amemar» = true ∧
     (context31ap6.drop 4).take 5 = ["של", "אבותי", "ולא", "של", "אבותיך"] ∧
     (words.drop 33).take 5 = ["אמר", "אמימר", "אנא", "נהרדעא", "אנא"] ∧
     (words.drop 43).take 4 = ["והלכתא", "טוען", "וחוזר", "וטוען:"]) ∧
    ((permit true false false clash coached ≠ permit false false false clash coached ↔ clash = false ∧ coached = false)) := by
  refine ⟨by decide, ?_⟩
  cases clash <;> cases coached <;> decide

end Talmud.ExplainingTheAncestralClaim
