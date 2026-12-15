import VerifiedTalmud.Catalog
/-! 119a:22–23. Compare the entitlement to keep the entire removed bundle under the Mishnah’s count and exception. Treat three by three as two minimum linear dimensions. -/
namespace Talmud.LaundererThreadsAndContrastingColor
open Catalog

def paragraph22 : List String := ["מתני׳", "מוכין", "שהכובס", "מוציא", "הרי", "אלו", "שלו", "והסורק", "מוציא", "הרי", "אלו", "של", "בעה\"ב", "כובס", "נוטל", "ג'", "חוטין", "והן", "שלו", "יתר", "מכן", "הרי", "אלו", "של", "בעה\"ב", "אם", "היה", "שחור", "ע\"ג", "הלבן", "נוטל", "את", "הכל", "והן", "שלו"]
def paragraph23 : List String := ["החייט", "ששייר", "את", "החוט", "כדי", "לתפור", "בו", "ומטלית", "שהיא", "ג'", "על", "ג'", "הרי", "אלו", "של", "בעה\"ב", "מה", "שהחרש", "מוציא", "במעצד", "הרי", "אלו", "שלו", "ובכשיל", "של", "בעל", "הבית", "ואם", "היה", "עושה", "אצל", "בעה\"ב", "אף", "הנסרים", "של", "בעה\"ב:"]

def words : List String := paragraph22 ++ paragraph23
abbrev keeps (contrast : Bool) (n : Nat) := contrast = true ∨ n ≤ 3
abbrev ownerPatch (w h : Nat) := 3 ≤ w ∧ 3 ≤ h

theorem textualCase (n : Nat) :
    ((words.drop 13).take 6 = ["כובס", "נוטל", "ג'", "חוטין", "והן", "שלו"] ∧
     (words.drop 25).take 10 = ["אם", "היה", "שחור", "ע\"ג", "הלבן", "נוטל", "את", "הכל", "והן", "שלו"]) ∧
    (keeps true n ∧ ¬ keeps false n ↔ 3 < n) := by
  refine ⟨by decide, ?_⟩
  simp [keeps]

theorem consequence (w h : Nat) :
    ((words.drop 42).take 9 = ["ומטלית", "שהיא", "ג'", "על", "ג'", "הרי", "אלו", "של", "בעה\"ב"]) ∧
    (¬ ownerPatch w h ∧ ownerPatch (w+1) h ↔ w = 2 ∧ 3 ≤ h) := by
  refine ⟨by decide, ?_⟩
  unfold ownerPatch
  omega

end Talmud.LaundererThreadsAndContrastingColor
