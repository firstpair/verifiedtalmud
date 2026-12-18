import VerifiedTalmud.Catalog
/-! 3a:1–3. The objection assumes a Sanctuary precedent. Compare direct placement there with placement in the hall alone, allowing a separate inference from shared design. Under the proposed analogy even a report about the hall can support the objection for a height exceeding twenty cubits. This models the challenge only. -/
namespace Talmud.CornicesAndTheDesignOfTheTwoEntrances
open Catalog

def paragraph1 : List String := ["לא", "תיהני", "ליה", "אמלתרא", "דהא", "היכל", "אמלתרא", "הויא", "ליה", "ואפי'", "הכי", "עשרים", "אמה", "הוא", "דגבוה", "דתנן", "חמש", "אמלתראות", "של", "מילה", "היו", "על", "גביו", "זו", "למעלה", "מזו", "וזו", "למעלה", "מזו"]
def paragraph2 : List String := ["והאי", "מאי", "תיובתא", "דילמא", "כי", "תניא", "ההיא", "דאמלתראות", "באולם", "תניא"]
def paragraph3 : List String := ["והאי", "מאי", "קושיא", "דילמא", "תבנית", "היכל", "כתבנית", "אולם"]

def words : List String := paragraph1 ++ paragraph2 ++ paragraph3
abbrev evidence1513 (sanctuary sameDesign : Bool) := sanctuary || sameDesign
abbrev challenge1513 (sanctuary sameDesign : Bool) (height : Nat) := evidence1513 sanctuary sameDesign && decide (20 < height)

theorem textualCase (s : Bool) :
    ((words.drop 0).take 4 = ["לא", "תיהני", "ליה", "אמלתרא"] ∧
     (words.drop 16).take 4 = ["חמש", "אמלתראות", "של", "מילה"] ∧
     (words.drop 37).take 2 = ["באולם", "תניא"]) ∧
    (evidence1513 true s ≠ evidence1513 false s ↔ s = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (h : Nat) :
    ((words.drop 11).take 2 = ["עשרים", "אמה"] ∧
     (words.drop 42).take 5 = ["דילמא", "תבנית", "היכל", "כתבנית", "אולם"]) ∧
    (challenge1513 false true h = true ↔ 21 ≤ h) := by
  refine ⟨by decide, ?_⟩
  simp [challenge1513, evidence1513] <;> omega

end Talmud.CornicesAndTheDesignOfTheTwoEntrances
