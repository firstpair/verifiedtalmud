import VerifiedTalmud.Catalog
/-! 26a:5–6. Measure from the boundary in cubits for both vines and other trees. Ignore unrelated restrictions. Measure vertical depth in handbreadths. The digging case concerns roots encountered in the course of the listed excavation. -/
namespace Talmud.TheFenceAndThePlowDepth
open Catalog

def paragraph5 : List String := ["מתני׳", "לא", "יטע", "אדם", "אילן", "סמוך", "לשדה", "חבירו", "אלא", "אם", "כן", "הרחיק", "ממנו", "ארבע", "אמות", "אחד", "גפנים", "ואחד", "כל", "אילן", "היה", "גדר", "בינתים", "זה", "סומך", "לגדר", "מכאן", "וזה", "סומך", "לגדר", "מכאן"]
def paragraph6 : List String := ["היו", "שרשים", "יוצאים", "לתוך", "של", "חבירו", "מעמיק", "ג'", "טפחים", "כדי", "שלא", "יעכב", "את", "המחרישה", "היה", "חופר", "בור", "שיח", "ומערה", "קוצץ", "ויורד", "והעצים", "שלו:"]

def words : List String := paragraph5 ++ paragraph6
abbrev mayPlant (fence : Bool) (cubits : Nat) := fence = true ∨ 4 ≤ cubits
abbrev withinDepth (digging : Bool) (hands : Nat) := digging = true ∨ hands ≤ 3

theorem textualCase (n : Nat) :
    ((words.drop 11).take 4 = ["הרחיק", "ממנו", "ארבע", "אמות"] ∧
     (words.drop 20).take 6 = ["היה", "גדר", "בינתים", "זה", "סומך", "לגדר"]) ∧
    ((mayPlant true n ∧ ¬ mayPlant false n) ↔ n < 4) := by
  refine ⟨by decide, ?_⟩
  simp [mayPlant]

theorem consequence (n : Nat) :
    ((words.drop 37).take 8 = ["מעמיק", "ג'", "טפחים", "כדי", "שלא", "יעכב", "את", "המחרישה"] ∧
     (words.drop 45).take 7 = ["היה", "חופר", "בור", "שיח", "ומערה", "קוצץ", "ויורד"]) ∧
    ((withinDepth true n ∧ ¬ withinDepth false n) ↔ 3 < n) := by
  refine ⟨by decide, ?_⟩
  simp [withinDepth]

end Talmud.TheFenceAndThePlowDepth
