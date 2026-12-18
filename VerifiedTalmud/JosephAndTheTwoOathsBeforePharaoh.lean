import VerifiedTalmud.Catalog
/-! 36b:21–22. Joseph’s first oath protects Pharaoh’s language secret and the other binds him to bury Jacob. Model Pharaoh’s aims as preserving secrecy and resolving the burial obligation. Couple the releases only for Joseph’s rhetorical reply. Compare the proposed release with the final permission. Seeking release is modeled as effective for this hypothetical only. -/
namespace Talmud.JosephAndTheTwoOathsBeforePharaoh
open Catalog

def paragraph21 : List String := ["אישתעי", "איהו", "בלשון", "הקדש", "לא", "הוה", "קא", "ידע", "מאי", "הוה", "אמר", "א\"ל", "אגמרי", "אגמריה", "ולא", "גמר", "אמר", "ליה", "אישתבע", "לי", "דלא", "מגלית", "אישתבע", "לו"]
def paragraph22 : List String := ["כי", "א\"ל", "(בראשית", "נ,", "ה)", "אבי", "השביעני", "לאמור", "א\"ל", "זיל", "איתשיל", "אשבועתך", "אמר", "ליה", "ואיתשלי", "נמי", "אדידך", "ואע\"ג", "דלא", "ניחא", "ליה", "א\"ל", "עלה", "וקבור", "את", "אביך", "כאשר", "השביעך"]

def words : List String := paragraph21 ++ paragraph22
abbrev acceptable1602 (allowBurial releaseBurial releaseSecret : Bool) := (allowBurial || releaseBurial) && !releaseSecret
def inPassage (p : Person) : Bool := [«joseph»,«pharaoh»,«jacob»].contains p

theorem textualCase (a r : Bool) :
    (inPassage «joseph» = true ∧
     inPassage «pharaoh» = true ∧
     inPassage «jacob» = true ∧
     (words.drop 18).take 6 = ["אישתבע", "לי", "דלא", "מגלית", "אישתבע", "לו"] ∧
     (words.drop 29).take 3 = ["אבי", "השביעני", "לאמור"] ∧
     (words.drop 38).take 3 = ["ואיתשלי", "נמי", "אדידך"]) ∧
    (acceptable1602 a r r = true ↔ a = true ∧ r = false) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases r <;> decide

theorem consequence (b s : Bool) :
    (inPassage «joseph» = true ∧
     inPassage «pharaoh» = true ∧
     inPassage «jacob» = true ∧
     (words.drop 33).take 3 = ["זיל", "איתשיל", "אשבועתך"] ∧
     (words.drop 46).take 6 = ["עלה", "וקבור", "את", "אביך", "כאשר", "השביעך"]) ∧
    (acceptable1602 false b s = true ↔ b = true ∧ s = false) := by
  refine ⟨by decide, ?_⟩
  cases b <;> cases s <;> decide

end Talmud.JosephAndTheTwoOathsBeforePharaoh
