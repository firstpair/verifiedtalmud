import VerifiedTalmud.Catalog
/-! 16a:11. Take the initial point as zero and measure elapsed days. Every whole day in the middle interval has a unique offset below thirty from the thirty-day mark. Moving a middle date forward thirty days always reaches the last marker or passes it. The distance to the marker is at most thirty days. -/
namespace Talmud.YehudaAndTheTwoNoticeIntervals
open Catalog

def words : List String := ["ומנלן", "דכפתינן", "ואסרינן", "ועבדינן", "הרדפה", "דכתיב", "(עזרא", "ז,", "כו)", "הן", "למות", "הן", "לשרושי", "הן", "לענש", "נכסין", "ולאסורין", "מאי", "לשרושי", "אמר", "אדא", "מרי", "אמר", "נחמיה", "בר", "ברוך", "אמר", "רב", "חייא", "בר", "אבין", "אמר", "רב", "יהודה", "הרדפה", "מאי", "הרדפה", "אמר", "רב", "יהודה", "בריה", "דרב", "שמואל", "בר", "שילת", "משמיה", "דרב", "מנדין", "לאלתר", "ושונין", "לאחר", "ל'", "ומחרימין", "לאחר", "ששים"]

def middle (elapsed : Nat) := 30 ≤ elapsed ∧ elapsed < 60

def inPassage (p : Person) : Bool :=
  if p = «rav-yehudah-b-yechezkel» then decide ((words.drop 31).take 4 = ["אמר", "רב", "יהודה", "הרדפה"]) else
  if p = «rav-hiyya-b-avin» then decide ((words.drop 27).take 4 = ["רב", "חייא", "בר", "אבין"]) else
  if p = «rav» then decide ((words.drop 45).take 2 = ["משמיה", "דרב"]) else
  false

theorem textualCase (d : Nat) :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «rav-hiyya-b-avin» = true ∧
     inPassage «rav» = true ∧
     (words.drop 48).take 1 = ["לאלתר"] ∧
     (words.drop 49).take 3 = ["ושונין", "לאחר", "ל'"] ∧
     (words.drop 53).take 2 = ["לאחר", "ששים"]) ∧
    (middle d ↔ d = 30 + (d - 30) ∧ d - 30 < 30) := by
  refine ⟨by decide, ?_⟩
  unfold middle
  omega

theorem consequence (d : Nat) :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «rav-hiyya-b-avin» = true ∧
     inPassage «rav» = true ∧
     (words.drop 49).take 3 = ["ושונין", "לאחר", "ל'"] ∧
     (words.drop 53).take 2 = ["לאחר", "ששים"]) ∧
    (middle d → (60 ≤ d+30 ∧ ¬ middle (d+30) ∧ 60-d ≤ 30)) := by
  refine ⟨by decide, ?_⟩
  unfold middle
  omega

end Talmud.YehudaAndTheTwoNoticeIntervals
