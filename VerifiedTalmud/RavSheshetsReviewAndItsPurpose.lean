import VerifiedTalmud.Catalog
/-! 68b:13. Count complete periods from a review boundary in the narrative of Rav Sheshet. A contradiction would require the personal motive to exclude every wider consequence. The reply concerns the initial motive. -/
namespace Talmud.RavSheshetsReviewAndItsPurpose
open Catalog

def words : List String := ["רב", "ששת", "כל", "תלתין", "יומין", "מהדר", "ליה", "תלמודיה", "ותלי", "וקאי", "בעיברא", "דדשא", "ואמר", "חדאי", "נפשאי", "חדאי", "נפשאי", "לך", "קראי", "לך", "תנאי", "איני", "והא\"ר", "אלעזר", "אילמלא", "תורה", "לא", "נתקיימו", "שמים", "וארץ", "שנאמר", "(ירמיהו", "לג,", "כה)", "אם", "לא", "בריתי", "יומם", "ולילה", "חקות", "שמים", "וארץ", "לא", "שמתי", "מעיקרא", "כי", "עביד", "איניש", "אדעתא", "דנפשי'", "קא", "עביד"]

abbrev reviews (days : Nat) := days / 30
abbrev conflict (personal wider exclusive : Bool) := personal && wider && exclusive

def inPassage (p : Person) : Bool :=
  if p = «rav-sheshet» then decide ((words.drop 0).take 2 = ["רב", "ששת"]) else
  if p = «rabbi-elazar-b-pedat» then decide ((words.drop 22).take 2 = ["והא\"ר", "אלעזר"]) else
  false

theorem textualCase (n r : Nat) :
    (inPassage «rav-sheshet» = true ∧
     inPassage «rabbi-elazar-b-pedat» = true ∧
     (words.drop 0).take 8 = ["רב", "ששת", "כל", "תלתין", "יומין", "מהדר", "ליה", "תלמודיה"]) ∧
    (reviews (30*n + r) = n ↔ r < 30) := by
  refine ⟨by decide, ?_⟩
  unfold reviews; omega

theorem consequence (e : Bool) :
    (inPassage «rav-sheshet» = true ∧
     inPassage «rabbi-elazar-b-pedat» = true ∧
     (words.drop 17).take 4 = ["לך", "קראי", "לך", "תנאי"] ∧
     (words.drop 24).take 6 = ["אילמלא", "תורה", "לא", "נתקיימו", "שמים", "וארץ"] ∧
     (words.drop 44).take 8 = ["מעיקרא", "כי", "עביד", "איניש", "אדעתא", "דנפשי'", "קא", "עביד"]) ∧
    (conflict true true e = true ↔ e = true) := by
  refine ⟨by decide, ?_⟩
  cases e <;> decide

end Talmud.RavSheshetsReviewAndItsPurpose
