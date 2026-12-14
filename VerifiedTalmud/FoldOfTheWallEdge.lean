import VerifiedTalmud.Catalog
/-! 4a:15–16. On Rav Huna’s first version the edge is folded outward. The first flag marks tampering, the second that it can be seen. A cut is recognisable, so the false claim fails. On the other version the edge is folded inward; plastering is also recognisable. -/
namespace Talmud.FoldOfTheWallEdge
open Catalog

def paragraph15 : List String := ["אלא", "אם", "רצה", "כונס", "לתוך", "שלו", "ובונה", "ועושה", "חזית:", "מאי", "חזית", "אמר", "רב", "הונא", "אכפיה", "ליה", "לקרנא", "לבר", "ונעביד", "מלגיו", "עביד", "חבריה", "נמי", "מלבר", "ואמר", "דידי", "ודידיה", "הוא", "אי", "הכי", "השתא", "נמי", "גייז", "ליה", "חבריה", "ואמר", "דידי", "ודידיה", "הוא", "גיזוזא", "מידע", "ידיע"]
def paragraph16 : List String := ["איכא", "דאמרי", "אמר", "רב", "הונא", "מיכפא", "לקרנא", "מלגיו", "ונעבד", "מלבר", "גייז", "ליה", "חבריה", "ואמר", "דידי", "ודידיה", "הוא", "אי", "הכי", "השתא", "נמי", "לייף", "ליה", "חבריה", "ואמר", "דידי", "ודידיה", "הוא", "ליפופא", "מידע", "ידיע", "והא", "מבחוץ", "קתני", "קשיא"]

def words : List String := paragraph15 ++ paragraph16
abbrev claimFails (tampered detectable : Bool) := !tampered || detectable

def inPassage (p : Person) : Bool :=
  if p = «rav-huna» then decide ((words.drop 11).take 3 = ["אמר", "רב", "הונא"]) else
  false

theorem textualCase (t d : Bool) :
    (inPassage «rav-huna» = true ∧
     (words.drop 39).take 3 = ["גיזוזא", "מידע", "ידיע"]) ∧
    (claimFails t d = false ↔ (t = true ∧ d = false)) := by
  refine ⟨by decide, ?_⟩
  cases t <;> cases d <;> decide

theorem consequence (d : Bool) :
    (inPassage «rav-huna» = true ∧
     (words.drop 70).take 3 = ["ליפופא", "מידע", "ידיע"]) ∧
    (claimFails true d = d) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

end Talmud.FoldOfTheWallEdge
