import VerifiedTalmud.Catalog
/-! 18a:5. Rabbi Yoshia reads the seven days together. Rabbi Yonatan contrasts the first and seventh days with the intervening ones. Exactly days two through six lie strictly between the two bounds. Every festival day is either one endpoint or an interior day. Having a festival day immediately before and after is equivalent to the second classification. -/
namespace Talmud.FiveIntermediateDaysInTheArgument
open Catalog

def words : List String := ["מנהני", "מילי", "דתנו", "רבנן", "(שמות", "כג,", "טו)", "את", "חג", "המצות", "תשמור", "שבעת", "ימים", "לימד", "על", "חולו", "של", "מועד", "שאסור", "בעשיית", "מלאכה", "דברי", "רבי", "יאשיה", "רבי", "יונתן", "אומר", "אינו", "צריך", "קל", "וחומר", "ומה", "ראשון", "ושביעי", "שאין", "קדושה", "לפניהן", "ולאחריהן", "אסור", "בעשיית", "מלאכה", "חולו", "של", "מועד", "שיש", "קדושה", "לפניהן", "ולאחריהן", "אינו", "דין", "שיהא", "אסור", "בעשיית", "מלאכה"]

def innerDay (d : Nat) := 1 < d ∧ d < 7

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yoshiah» then decide ((words.drop 22).take 2 = ["רבי", "יאשיה"]) else
  if p = «rabbi-yonatan» then decide ((words.drop 24).take 2 = ["רבי", "יונתן"]) else
  false

theorem textualCase (d : Nat) :
    (inPassage «rabbi-yoshiah» = true ∧
     inPassage «rabbi-yonatan» = true ∧
     (words.drop 7).take 6 = ["את", "חג", "המצות", "תשמור", "שבעת", "ימים"] ∧
     (words.drop 31).take 3 = ["ומה", "ראשון", "ושביעי"] ∧
     (words.drop 41).take 7 = ["חולו", "של", "מועד", "שיש", "קדושה", "לפניהן", "ולאחריהן"]) ∧
    (innerDay d ↔ 2 ≤ d ∧ d ≤ 6) := by
  refine ⟨by decide, ?_⟩
  unfold innerDay
  omega

theorem consequence (d : Nat) :
    (inPassage «rabbi-yoshiah» = true ∧
     inPassage «rabbi-yonatan» = true ∧
     (words.drop 32).take 2 = ["ראשון", "ושביעי"] ∧
     (words.drop 41).take 7 = ["חולו", "של", "מועד", "שיש", "קדושה", "לפניהן", "ולאחריהן"]) ∧
    (1 ≤ d → d ≤ 7 → (d = 1 ∨ d = 7 ∨ innerDay d) ∧ (innerDay d ↔ 1 ≤ d-1 ∧ d+1 ≤ 7)) := by
  refine ⟨by decide, ?_⟩
  unfold innerDay
  omega

end Talmud.FiveIntermediateDaysInTheArgument
